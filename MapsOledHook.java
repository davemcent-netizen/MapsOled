package dev.s22.mapsoled;

import android.app.Activity;
import android.app.Application;
import android.app.Notification;
import android.app.NotificationManager;
import android.app.Service;
import android.content.Context;
import android.content.Intent;
import android.content.IntentFilter;
import android.content.res.Configuration;
import android.content.res.Resources;
import android.content.res.TypedArray;
import android.graphics.Bitmap;
import android.graphics.BlendMode;
import android.graphics.BlendModeColorFilter;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.ColorFilter;
import android.graphics.LinearGradient;
import android.graphics.Paint;
import android.graphics.Path;
import android.graphics.PorterDuff;
import android.graphics.PorterDuffColorFilter;
import android.graphics.Rect;
import android.graphics.RectF;
import android.graphics.Typeface;
import android.graphics.drawable.ColorDrawable;
import android.graphics.drawable.Drawable;
import android.graphics.drawable.GradientDrawable;
import android.graphics.drawable.Icon;
import android.os.BatteryManager;
import android.os.Bundle;
import android.os.Handler;
import android.os.Looper;
import android.os.Process;
import android.os.SystemClock;
import android.util.DisplayMetrics;
import android.util.TypedValue;
import android.view.Gravity;
import android.view.MotionEvent;
import android.view.View;
import android.view.ViewConfiguration;
import android.view.ViewGroup;
import android.view.Window;
import android.view.WindowManager;
import android.widget.Button;
import android.widget.FrameLayout;
import android.widget.ImageView;
import android.widget.LinearLayout;
import android.widget.TextView;

import java.io.File;
import java.io.FileOutputStream;
import java.lang.ref.WeakReference;
import java.nio.charset.StandardCharsets;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Date;
import java.util.HashSet;
import java.util.Iterator;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.WeakHashMap;
import java.util.concurrent.LinkedBlockingQueue;
import java.util.concurrent.ThreadPoolExecutor;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicReference;

import de.robv.android.xposed.IXposedHookLoadPackage;
import de.robv.android.xposed.XC_MethodHook;
import de.robv.android.xposed.XposedBridge;
import de.robv.android.xposed.XposedHelpers;
import de.robv.android.xposed.callbacks.XC_LoadPackage;

public final class MapsOledHook implements IXposedHookLoadPackage {

    private static final String VERSION  = "v1.3";
    private static final String PKG_MAPS = "com.google.android.apps.maps";

    // Sentinel outputs outside 0x0E..0x46 -> 100% idempotent
    private static final int OLED_BLACK   = 0xFF000000;
    private static final int OLED_SURFACE = 0xFF0B0B0F;
    private static final int BORDER_COLOR = 0xFF4A4E5A;
    private static final int BLACK_MAX    = 0x24;

    private static final String TAG_PILL    = "s22_maps_oled_pill";
    private static final String TAG_OVERLAY = "s22_maps_oled_overlay";

    private static volatile boolean sNightMode = true;
    private static volatile float sDensity = 3.5f;
    private static volatile float sStrokePx = 3.5f;
    private static volatile float sMinShapePx = 75f;
    private static volatile float sDividerMaxPx = 10f;
    private static volatile float sBarMaxPx = 420f;
    private static volatile float sFullScreenW = 1410f;
    private static volatile float sFullScreenH = 2700f;
    private static volatile String sLastErr;

    // Lifecycle & Navigation state (WeakHashMap prevents Activity leaks)
    private static volatile Context sAppContext;
    private static volatile WeakReference<Activity> sTopActivity = new WeakReference<>(null);
    private static final Set<Activity> STARTED_ACTIVITIES =
            Collections.synchronizedSet(Collections.newSetFromMap(new WeakHashMap<>()));
    private static final Set<String> ACTIVE_NAV_NOTIFS =
            Collections.synchronizedSet(new HashSet<>());
    private static volatile boolean sInPip = false;
    private static volatile boolean sNavActive = false;
    private static volatile String sLastGpsState = "";

    // Per-Activity saved window brightness & keep-screen-on state
    private static final class SavedWinState {
        final float brightness;
        final boolean hadKeepScreenOn;
        SavedWinState(float b, boolean k) {
            this.brightness = b;
            this.hadKeepScreenOn = k;
        }
    }
    private static final Map<Activity, SavedWinState> SAVED_WIN_STATES =
            Collections.synchronizedMap(new WeakHashMap<>());

    // Power-Saving OLED Navigation Overlay state (strictly main-thread for Bitmap/UI fields)
    private static volatile boolean sOledNavEnabled = false;
    private static volatile int sBrightStep = 0; // 0=DIM (0.06), 1=MID (0.22), 2=AUTO (-1)
    private static volatile String sNavTitle = "Navigating...";
    private static volatile String sNavText = "";
    private static volatile String sNavSub = "";
    private static volatile String sLastNavSig = "";
    private static Bitmap sNavIconBitmap = null; // Detached 128x128 bitmap (never retains View/Context)
    private static long sLastOverlayTapMs = 0L;
    private static int sBurnInStep = 0;
    private static float sPillY = -1f;
    private static boolean sPillOnLeft = false;

    // Lazily initialized after process main Looper is prepared (never in <clinit>)
    private static volatile Handler sMainHandler;
    private static volatile ThreadPoolExecutor sIpcExec;
    private static final AtomicReference<String> PENDING_IPC = new AtomicReference<>(null);

    private static final int[][] SHIFT_DP = {
            {0, 0}, {5, -4}, {-5, -4}, {5, 4}, {-5, 4}, {0, -6}, {0, 6}
    };

    private static final Runnable TICK_TASK = new Runnable() {
        @Override
        public void run() {
            if (!sOledNavEnabled || !sNavActive || sInPip) return;
            Activity act = sTopActivity.get();
            if (act == null || act.isFinishing() || act.isDestroyed()) return;
            View ov = findTaggedView(act, TAG_OVERLAY);
            if (ov instanceof FrameLayout && ov.getVisibility() == View.VISIBLE) {
                View content = ov.findViewWithTag("s22_oled_center");
                if (content != null) {
                    sBurnInStep = (sBurnInStep + 1) % SHIFT_DP.length;
                    content.setTranslationX(dp(SHIFT_DP[sBurnInStep][0]));
                    content.setTranslationY(dp(SHIFT_DP[sBurnInStep][1]));
                }
                updateStatusHeader((FrameLayout) ov);
            }
            postMainDelayed(this, 60_000L);
        }
    };

    // Zero-allocation per-thread scratch objects
    private static final ThreadLocal<Boolean> IN_HOOK = ThreadLocal.withInitial(() -> Boolean.FALSE);
    private static final ThreadLocal<Paint> BORDER_PAINT = ThreadLocal.withInitial(() -> {
        Paint p = new Paint(Paint.ANTI_ALIAS_FLAG);
        p.setStyle(Paint.Style.STROKE);
        p.setStrokeJoin(Paint.Join.ROUND);
        p.setStrokeCap(Paint.Cap.ROUND);
        p.setColor(BORDER_COLOR);
        return p;
    });
    private static final ThreadLocal<Paint> DIVIDER_PAINT = ThreadLocal.withInitial(Paint::new);
    private static final ThreadLocal<Paint> BLACK_PAINT = ThreadLocal.withInitial(Paint::new);
    private static final ThreadLocal<RectF> TMP_RECT = ThreadLocal.withInitial(RectF::new);

    private static volatile boolean sHasPdFilters = false;
    private static final Set<ColorFilter> OUTLINED_PD_FILTERS =
            Collections.synchronizedSet(Collections.newSetFromMap(new WeakHashMap<>()));

    private static Handler getMainHandler() {
        Handler h = sMainHandler;
        if (h != null) return h;
        Looper mainLooper = Looper.getMainLooper();
        if (mainLooper == null) return null;
        synchronized (MapsOledHook.class) {
            if (sMainHandler == null) {
                sMainHandler = new Handler(mainLooper);
            }
            return sMainHandler;
        }
    }

    private static void postMain(Runnable r) {
        Handler h = getMainHandler();
        if (h != null) h.post(r);
    }

    private static void postMainDelayed(Runnable r, long delayMs) {
        Handler h = getMainHandler();
        if (h != null) h.postDelayed(r, delayMs);
    }

    private static void removeMainCallbacks(Runnable r) {
        Handler h = sMainHandler;
        if (h != null) h.removeCallbacks(r);
    }

    private static ThreadPoolExecutor getIpcExecutor() {
        ThreadPoolExecutor ex = sIpcExec;
        if (ex != null) return ex;
        synchronized (MapsOledHook.class) {
            if (sIpcExec == null) {
                ThreadPoolExecutor pool = new ThreadPoolExecutor(
                        1, 1, 15L, TimeUnit.SECONDS,
                        new LinkedBlockingQueue<>(4),
                        r -> {
                            Thread t = new Thread(r, "MapsOledIpc");
                            t.setDaemon(true);
                            return t;
                        },
                        new ThreadPoolExecutor.DiscardPolicy());
                pool.allowCoreThreadTimeOut(true);
                sIpcExec = pool;
            }
            return sIpcExec;
        }
    }

    @Override
    public void handleLoadPackage(XC_LoadPackage.LoadPackageParam lpparam) {
        if (!PKG_MAPS.equals(lpparam.packageName)) return;
        if (lpparam.processName != null && !PKG_MAPS.equals(lpparam.processName)) return;

        initMetrics();
        refreshNightMode(null);

        hookPaintAndFilters();
        hookCanvasClass(Canvas.class);
        Class<?> recCanvas = XposedHelpers.findClassIfExists("android.graphics.BaseRecordingCanvas", null);
        if (recCanvas != null) {
            hookCanvasClass(recCanvas);
        }
        hookViewsAndDrawables();
        hookResources();
        hookLifecycleAndNavigation();

        XposedBridge.log("[MapsOLED] " + VERSION + " active for " + PKG_MAPS
                + " (density=" + sDensity + ", night=" + sNightMode + ")");
    }

    private static void initMetrics() {
        try {
            DisplayMetrics dm = Resources.getSystem().getDisplayMetrics();
            if (dm != null && dm.density > 0f) {
                sDensity = dm.density;
                sStrokePx = Math.max(2f, Math.round(sDensity * 1.0f));
                sMinShapePx = sDensity * 20f;
                sDividerMaxPx = Math.max(4f, sDensity * 3.0f);
                sBarMaxPx = sDensity * 120f;
                sFullScreenW = dm.widthPixels * 0.98f;
                sFullScreenH = dm.heightPixels * 0.88f;
            }
        } catch (Throwable ignored) {}
    }

    private static int dp(float v) {
        return Math.round(v * sDensity);
    }

    private static void logOnce(String msg) {
        if (!msg.equals(sLastErr)) {
            sLastErr = msg;
            XposedBridge.log("[MapsOLED] " + msg);
        }
    }

    private static void refreshNightMode(Configuration cfg) {
        try {
            Configuration c = (cfg != null) ? cfg : Resources.getSystem().getConfiguration();
            if (c != null) {
                sNightMode = (c.uiMode & Configuration.UI_MODE_NIGHT_MASK) == Configuration.UI_MODE_NIGHT_YES;
            }
        } catch (Throwable ignored) {}
    }

    private static boolean shouldThemeDark() {
        return sNightMode || sNavActive;
    }

    // --- Color Mapping (Preserves green/yellow/red traffic & blue route lines) ---

    private static boolean isDarkSurfaceTone(int r, int g, int b) {
        int max = Math.max(r, Math.max(g, b));
        int min = Math.min(r, Math.min(g, b));
        int chroma = max - min;
        boolean isDarkNeutral = (chroma <= 14);
        boolean isCoolSlate   = (b >= g && g >= r && chroma <= 24);
        return (isDarkNeutral || isCoolSlate) && max >= 0x0E && max <= 0x46;
    }

    private static int mapColor(int color) {
        if (!shouldThemeDark()) return color;
        int a = (color >>> 24) & 0xFF;
        if (a < 0xD0) return color;
        int r = (color >> 16) & 0xFF;
        int g = (color >> 8) & 0xFF;
        int b = color & 0xFF;
        if (!isDarkSurfaceTone(r, g, b)) return color;
        int max = Math.max(r, Math.max(g, b));
        return (max <= BLACK_MAX) ? (a << 24) : ((a << 24) | (OLED_SURFACE & 0x00FFFFFF));
    }

    private static int mapToBlackOnly(int color) {
        if (!shouldThemeDark()) return color;
        int a = (color >>> 24) & 0xFF;
        if (a < 0xD0) return color;
        int r = (color >> 16) & 0xFF;
        int g = (color >> 8) & 0xFF;
        int b = color & 0xFF;
        return isDarkSurfaceTone(r, g, b) ? (a << 24) : color;
    }

    private static long mapColorLong(long colorLong) {
        if (!shouldThemeDark() || colorLong == 0L) return colorLong;
        try {
            if (!Color.isSrgb(colorLong)) return colorLong;
            int argb = Color.toArgb(colorLong);
            int mapped = mapColor(argb);
            return (mapped != argb) ? Color.pack(mapped) : colorLong;
        } catch (Throwable ignored) {
            return colorLong;
        }
    }

    private static long mapToBlackOnlyLong(long colorLong) {
        if (!shouldThemeDark() || colorLong == 0L) return colorLong;
        try {
            if (!Color.isSrgb(colorLong)) return colorLong;
            int argb = Color.toArgb(colorLong);
            int mapped = mapToBlackOnly(argb);
            return (mapped != argb) ? Color.pack(mapped) : colorLong;
        } catch (Throwable ignored) {
            return colorLong;
        }
    }

    private static boolean shouldOutlineFill(Paint p) {
        if (p == null) return false;
        if (p.getStyle() != Paint.Style.FILL) return false;
        if (p.getShader() != null) return false;
        if (p.getAlpha() < 0x40) return false;

        int c = p.getColor();
        if ((c & 0x00FFFFFF) == (OLED_SURFACE & 0x00FFFFFF) && ((c >>> 24) & 0xFF) >= 0xD0) {
            return true;
        }
        ColorFilter cf = p.getColorFilter();
        if (cf == null) return false;
        if (cf instanceof BlendModeColorFilter) {
            int cfc = ((BlendModeColorFilter) cf).getColor();
            return (cfc & 0x00FFFFFF) == (OLED_SURFACE & 0x00FFFFFF) && ((cfc >>> 24) & 0xFF) >= 0xD0;
        }
        return sHasPdFilters && (cf instanceof PorterDuffColorFilter) && OUTLINED_PD_FILTERS.contains(cf);
    }

    private static boolean isValidBorderBounds(float w, float h) {
        if (w < sMinShapePx || h < sMinShapePx) return false;
        if (w >= sFullScreenW && (h >= sFullScreenH || h <= sBarMaxPx)) return false;
        return true;
    }

    private static boolean isFullWidthBarOrCanvas(float w, float h) {
        return w >= sFullScreenW && h > sDividerMaxPx && (h <= sBarMaxPx || h >= sFullScreenH);
    }

    private static Paint getBorderPaint(int alpha) {
        Paint bp = BORDER_PAINT.get();
        bp.setStrokeWidth(sStrokePx);
        bp.setColor(BORDER_COLOR);
        bp.setAlpha(alpha);
        return bp;
    }

    private static Paint getDividerPaint(Paint orig) {
        Paint dp = DIVIDER_PAINT.get();
        dp.set(orig);
        dp.setColor(BORDER_COLOR);
        dp.setColorFilter(null);
        return dp;
    }

    private static Paint getBlackPaint(Paint orig) {
        Paint bp = BLACK_PAINT.get();
        bp.set(orig);
        bp.setColor(OLED_BLACK);
        bp.setColorFilter(null);
        return bp;
    }

    // --- Paint, Canvas, View & Resource OLED Hooks ---

    private static void hookPaintAndFilters() {
        try {
            XposedHelpers.findAndHookMethod(Paint.class, "setColor", int.class, new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (Boolean.TRUE.equals(IN_HOOK.get())) return;
                    int c = (Integer) param.args[0];
                    int m = mapColor(c);
                    if (m != c) param.args[0] = m;
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Paint.class, "setColor", long.class, new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (Boolean.TRUE.equals(IN_HOOK.get())) return;
                    long cl = (Long) param.args[0];
                    long ml = mapColorLong(cl);
                    if (ml != cl) param.args[0] = ml;
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Paint.class, "setARGB", int.class, int.class, int.class, int.class, new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (Boolean.TRUE.equals(IN_HOOK.get())) return;
                    int a = (Integer) param.args[0];
                    int r = (Integer) param.args[1];
                    int g = (Integer) param.args[2];
                    int b = (Integer) param.args[3];
                    int c = (a << 24) | ((r & 0xFF) << 16) | ((g & 0xFF) << 8) | (b & 0xFF);
                    int m = mapColor(c);
                    if (m != c) {
                        param.args[0] = (m >>> 24) & 0xFF;
                        param.args[1] = (m >> 16) & 0xFF;
                        param.args[2] = (m >> 8) & 0xFF;
                        param.args[3] = m & 0xFF;
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookConstructor(BlendModeColorFilter.class, int.class, BlendMode.class, new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    int c = (Integer) param.args[0];
                    int m = mapColor(c);
                    if (m != c) param.args[0] = m;
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookConstructor(PorterDuffColorFilter.class, int.class, PorterDuff.Mode.class, new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    int c = (Integer) param.args[0];
                    int m = mapColor(c);
                    if (m != c) param.args[0] = m;
                }

                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    int c = (Integer) param.args[0];
                    if ((c & 0x00FFFFFF) == (OLED_SURFACE & 0x00FFFFFF)
                            && ((c >>> 24) & 0xFF) >= 0xD0
                            && param.thisObject instanceof ColorFilter) {
                        OUTLINED_PD_FILTERS.add((ColorFilter) param.thisObject);
                        sHasPdFilters = true;
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllConstructors(LinearGradient.class, new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (param.args == null || param.args.length < 6) return;
                    Object a4 = param.args[4];
                    if (a4 instanceof Integer && param.args[5] instanceof Integer) {
                        int c0 = (Integer) a4;
                        int c1 = (Integer) param.args[5];
                        int m0 = mapToBlackOnly(c0);
                        int m1 = mapToBlackOnly(c1);
                        if (m0 != c0) param.args[4] = m0;
                        if (m1 != c1) param.args[5] = m1;
                    } else if (a4 instanceof int[]) {
                        int[] src = (int[]) a4;
                        int[] copy = null;
                        for (int i = 0; i < src.length; i++) {
                            int m = mapToBlackOnly(src[i]);
                            if (m != src[i]) {
                                if (copy == null) copy = src.clone();
                                copy[i] = m;
                            }
                        }
                        if (copy != null) param.args[4] = copy;
                    } else if (a4 instanceof Long && param.args[5] instanceof Long) {
                        long c0 = (Long) a4;
                        long c1 = (Long) param.args[5];
                        long m0 = mapToBlackOnlyLong(c0);
                        long m1 = mapToBlackOnlyLong(c1);
                        if (m0 != c0) param.args[4] = m0;
                        if (m1 != c1) param.args[5] = m1;
                    } else if (a4 instanceof long[]) {
                        long[] src = (long[]) a4;
                        long[] copy = null;
                        for (int i = 0; i < src.length; i++) {
                            long m = mapToBlackOnlyLong(src[i]);
                            if (m != src[i]) {
                                if (copy == null) copy = src.clone();
                                copy[i] = m;
                            }
                        }
                        if (copy != null) param.args[4] = copy;
                    }
                }
            });
        } catch (Throwable ignored) {}
    }

    private static void hookCanvasClass(Class<?> canvasCls) {
        try {
            XposedBridge.hookAllMethods(canvasCls, "drawColor", new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (param.args == null || param.args.length == 0) return;
                    Object a0 = param.args[0];
                    if (a0 instanceof Integer) {
                        int c = (Integer) a0;
                        int m = mapToBlackOnly(c);
                        if (m != c) param.args[0] = m;
                    } else if (a0 instanceof Long) {
                        long cl = (Long) a0;
                        long ml = mapToBlackOnlyLong(cl);
                        if (ml != cl) param.args[0] = ml;
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllMethods(canvasCls, "drawRoundRect", new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (Boolean.TRUE.equals(IN_HOOK.get()) || param.args == null) return;
                    float w, h;
                    int paintIdx;
                    if (param.args.length == 7 && param.args[6] instanceof Paint) {
                        w = Math.abs((Float) param.args[2] - (Float) param.args[0]);
                        h = Math.abs((Float) param.args[3] - (Float) param.args[1]);
                        paintIdx = 6;
                    } else if (param.args.length == 4 && param.args[0] instanceof RectF && param.args[3] instanceof Paint) {
                        RectF rf = (RectF) param.args[0];
                        w = Math.abs(rf.width());
                        h = Math.abs(rf.height());
                        paintIdx = 3;
                    } else {
                        return;
                    }
                    Paint p = (Paint) param.args[paintIdx];
                    if (shouldOutlineFill(p) && isFullWidthBarOrCanvas(w, h)) {
                        IN_HOOK.set(Boolean.TRUE);
                        try { param.args[paintIdx] = getBlackPaint(p); } finally { IN_HOOK.set(Boolean.FALSE); }
                    }
                }

                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (Boolean.TRUE.equals(IN_HOOK.get()) || param.args == null) return;
                    float l, t, r, b, rx, ry;
                    Paint p;
                    if (param.args.length == 7 && param.args[6] instanceof Paint) {
                        l = (Float) param.args[0];
                        t = (Float) param.args[1];
                        r = (Float) param.args[2];
                        b = (Float) param.args[3];
                        rx = (Float) param.args[4];
                        ry = (Float) param.args[5];
                        p = (Paint) param.args[6];
                    } else if (param.args.length == 4 && param.args[0] instanceof RectF && param.args[3] instanceof Paint) {
                        RectF rf = (RectF) param.args[0];
                        l = rf.left;
                        t = rf.top;
                        r = rf.right;
                        b = rf.bottom;
                        rx = (Float) param.args[1];
                        ry = (Float) param.args[2];
                        p = (Paint) param.args[3];
                    } else {
                        return;
                    }

                    if (!shouldOutlineFill(p)) return;
                    float left = Math.min(l, r), right = Math.max(l, r);
                    float top = Math.min(t, b), bottom = Math.max(t, b);
                    if (!isValidBorderBounds(right - left, bottom - top)) return;

                    float inset = sStrokePx * 0.5f;
                    IN_HOOK.set(Boolean.TRUE);
                    try {
                        ((Canvas) param.thisObject).drawRoundRect(
                                left + inset, top + inset, right - inset, bottom - inset,
                                Math.max(0f, rx - inset), Math.max(0f, ry - inset),
                                getBorderPaint(p.getAlpha()));
                    } finally {
                        IN_HOOK.set(Boolean.FALSE);
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllMethods(canvasCls, "drawPath", new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (Boolean.TRUE.equals(IN_HOOK.get()) || param.args == null || param.args.length != 2) return;
                    if (!(param.args[0] instanceof Path) || !(param.args[1] instanceof Paint)) return;
                    Paint p = (Paint) param.args[1];
                    if (!shouldOutlineFill(p)) return;
                    RectF bounds = TMP_RECT.get();
                    ((Path) param.args[0]).computeBounds(bounds, true);
                    if (isFullWidthBarOrCanvas(bounds.width(), bounds.height())) {
                        IN_HOOK.set(Boolean.TRUE);
                        try { param.args[1] = getBlackPaint(p); } finally { IN_HOOK.set(Boolean.FALSE); }
                    }
                }

                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (Boolean.TRUE.equals(IN_HOOK.get()) || param.args == null || param.args.length != 2) return;
                    if (!(param.args[0] instanceof Path) || !(param.args[1] instanceof Paint)) return;
                    Paint p = (Paint) param.args[1];
                    if (!shouldOutlineFill(p)) return;
                    Path path = (Path) param.args[0];
                    RectF bounds = TMP_RECT.get();
                    path.computeBounds(bounds, true);
                    if (!isValidBorderBounds(bounds.width(), bounds.height())) return;
                    IN_HOOK.set(Boolean.TRUE);
                    try {
                        ((Canvas) param.thisObject).drawPath(path, getBorderPaint(p.getAlpha()));
                    } finally {
                        IN_HOOK.set(Boolean.FALSE);
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllMethods(canvasCls, "drawRect", new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (Boolean.TRUE.equals(IN_HOOK.get()) || param.args == null) return;
                    float w, h;
                    int paintIdx;
                    if (param.args.length == 5 && param.args[4] instanceof Paint) {
                        w = Math.abs((Float) param.args[2] - (Float) param.args[0]);
                        h = Math.abs((Float) param.args[3] - (Float) param.args[1]);
                        paintIdx = 4;
                    } else if (param.args.length == 2 && param.args[1] instanceof Paint) {
                        paintIdx = 1;
                        if (param.args[0] instanceof RectF) {
                            RectF rf = (RectF) param.args[0];
                            w = rf.width();
                            h = rf.height();
                        } else if (param.args[0] instanceof Rect) {
                            Rect rc = (Rect) param.args[0];
                            w = rc.width();
                            h = rc.height();
                        } else {
                            return;
                        }
                    } else {
                        return;
                    }
                    Paint p = (Paint) param.args[paintIdx];
                    if (shouldOutlineFill(p)) {
                        if (w <= sDividerMaxPx || h <= sDividerMaxPx) {
                            IN_HOOK.set(Boolean.TRUE);
                            try { param.args[paintIdx] = getDividerPaint(p); } finally { IN_HOOK.set(Boolean.FALSE); }
                        } else if (w >= sFullScreenW) {
                            IN_HOOK.set(Boolean.TRUE);
                            try { param.args[paintIdx] = getBlackPaint(p); } finally { IN_HOOK.set(Boolean.FALSE); }
                        }
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllMethods(canvasCls, "drawLine", new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (Boolean.TRUE.equals(IN_HOOK.get()) || param.args == null || param.args.length != 5) return;
                    if (!(param.args[4] instanceof Paint)) return;
                    Paint p = (Paint) param.args[4];
                    if ((p.getColor() & 0x00FFFFFF) == (OLED_SURFACE & 0x00FFFFFF)) {
                        IN_HOOK.set(Boolean.TRUE);
                        try { param.args[4] = getDividerPaint(p); } finally { IN_HOOK.set(Boolean.FALSE); }
                    }
                }
            });
        } catch (Throwable ignored) {}
    }

    private static void hookViewsAndDrawables() {
        XC_MethodHook remapArg0 = new XC_MethodHook() {
            @Override
            protected void beforeHookedMethod(MethodHookParam param) {
                int c = (Integer) param.args[0];
                int m = mapColor(c);
                if (m != c) param.args[0] = m;
            }
        };
        XC_MethodHook remapBlackArg0 = new XC_MethodHook() {
            @Override
            protected void beforeHookedMethod(MethodHookParam param) {
                int c = (Integer) param.args[0];
                int m = mapToBlackOnly(c);
                if (m != c) param.args[0] = m;
            }
        };

        try { XposedHelpers.findAndHookMethod(View.class, "setBackgroundColor", int.class, remapArg0); } catch (Throwable ignored) {}
        try { XposedHelpers.findAndHookConstructor(ColorDrawable.class, int.class, remapArg0); } catch (Throwable ignored) {}
        try { XposedHelpers.findAndHookMethod(ColorDrawable.class, "setColor", int.class, remapArg0); } catch (Throwable ignored) {}
        try { XposedHelpers.findAndHookMethod(Window.class, "setStatusBarColor", int.class, remapBlackArg0); } catch (Throwable ignored) {}
        try { XposedHelpers.findAndHookMethod(Window.class, "setNavigationBarColor", int.class, remapBlackArg0); } catch (Throwable ignored) {}
    }

    private static void hookResources() {
        XC_MethodHook remapResColor = new XC_MethodHook() {
            @Override
            protected void afterHookedMethod(MethodHookParam param) {
                Object res = param.getResult();
                if (res instanceof Integer) {
                    int c = (Integer) res;
                    int m = mapColor(c);
                    if (m != c) param.setResult(m);
                }
            }
        };
        try { XposedHelpers.findAndHookMethod(Resources.class, "getColor", int.class, Resources.Theme.class, remapResColor); } catch (Throwable ignored) {}
        try { XposedHelpers.findAndHookMethod(Resources.class, "getColor", int.class, remapResColor); } catch (Throwable ignored) {}
        try { XposedHelpers.findAndHookMethod(TypedArray.class, "getColor", int.class, int.class, remapResColor); } catch (Throwable ignored) {}
    }

    // --- Activity Lifecycle, PiP, Navigation Notification & Auto-GPS Hooks ---

    private static void hookLifecycleAndNavigation() {
        try {
            XposedHelpers.findAndHookMethod(Application.class, "onCreate", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (param.thisObject instanceof Context) {
                        sAppContext = ((Context) param.thisObject).getApplicationContext();
                        refreshNightMode(sAppContext.getResources().getConfiguration());
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Application.class, "onConfigurationChanged", Configuration.class, new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (param.args != null && param.args.length > 0 && param.args[0] instanceof Configuration) {
                        refreshNightMode((Configuration) param.args[0]);
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Activity.class, "onCreate", Bundle.class, new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (!(param.thisObject instanceof Activity)) return;
                    Activity act = (Activity) param.thisObject;
                    if (sAppContext == null) sAppContext = act.getApplicationContext();
                    refreshNightMode(act.getResources().getConfiguration());
                    if (isNavActivity(act)) {
                        forceNightConfig(act);
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Activity.class, "onStart", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (!(param.thisObject instanceof Activity)) return;
                    Activity act = (Activity) param.thisObject;
                    if (sAppContext == null) sAppContext = act.getApplicationContext();
                    boolean wasEmpty = STARTED_ACTIVITIES.isEmpty();
                    STARTED_ACTIVITIES.add(act);
                    sTopActivity = new WeakReference<>(act);
                    sInPip = act.isInPictureInPictureMode();
                    if (isNavActivity(act)) {
                        sNavActive = true;
                        forceNightConfig(act);
                    }
                    syncGpsState("act_start", wasEmpty);
                    WeakReference<Activity> ref = new WeakReference<>(act);
                    postMain(() -> syncOledUi(ref.get()));
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Activity.class, "onResume", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (!(param.thisObject instanceof Activity)) return;
                    Activity act = (Activity) param.thisObject;
                    refreshNightMode(act.getResources().getConfiguration());
                    STARTED_ACTIVITIES.add(act);
                    sTopActivity = new WeakReference<>(act);
                    sInPip = act.isInPictureInPictureMode();
                    syncGpsState("act_resume", false);
                    WeakReference<Activity> ref = new WeakReference<>(act);
                    postMain(() -> syncOledUi(ref.get()));
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Activity.class, "onPause", new XC_MethodHook() {
                @Override
                protected void beforeHookedMethod(MethodHookParam param) {
                    if (!(param.thisObject instanceof Activity)) return;
                    Activity act = (Activity) param.thisObject;
                    if (sOledNavEnabled) {
                        removeMainCallbacks(TICK_TASK);
                        restoreWindowState(act);
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Activity.class, "onStop", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (!(param.thisObject instanceof Activity)) return;
                    Activity act = (Activity) param.thisObject;
                    STARTED_ACTIVITIES.remove(act);
                    if (STARTED_ACTIVITIES.isEmpty()) {
                        sInPip = false;
                    }
                    syncGpsState("act_stop", false);
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Activity.class, "onDestroy", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (!(param.thisObject instanceof Activity)) return;
                    Activity act = (Activity) param.thisObject;
                    STARTED_ACTIVITIES.remove(act);
                    detachOledViews(act);
                    SAVED_WIN_STATES.remove(act);
                    if (sTopActivity.get() == act) {
                        removeMainCallbacks(TICK_TASK);
                    }
                    if (STARTED_ACTIVITIES.isEmpty()) {
                        sInPip = false;
                    }
                    if (isNavActivity(act) && ACTIVE_NAV_NOTIFS.isEmpty()) {
                        sNavActive = false;
                        sOledNavEnabled = false;
                        clearNavIconBitmap();
                    }
                    syncGpsState("act_destroy", false);
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllMethods(Activity.class, "onPictureInPictureModeChanged", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (!(param.thisObject instanceof Activity)) return;
                    if (param.args == null || param.args.length == 0 || !(param.args[0] instanceof Boolean)) return;
                    Activity act = (Activity) param.thisObject;
                    sInPip = (Boolean) param.args[0];
                    if (sInPip) {
                        sOledNavEnabled = false;
                        removeMainCallbacks(TICK_TASK);
                        restoreWindowState(act);
                    }
                    syncGpsState(sInPip ? "pip_enter" : "pip_exit", false);
                    WeakReference<Activity> ref = new WeakReference<>(act);
                    postMain(() -> syncOledUi(ref.get()));
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(Service.class, "onCreate", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (sAppContext == null && param.thisObject instanceof Context) {
                        sAppContext = ((Context) param.thisObject).getApplicationContext();
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllMethods(Service.class, "startForeground", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (param.args == null || param.args.length < 2) return;
                    if (!(param.args[0] instanceof Integer) || !(param.args[1] instanceof Notification)) return;
                    handleNotificationPosted("fg", (Integer) param.args[0], (Notification) param.args[1]);
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllMethods(Service.class, "stopForeground", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    boolean removing = false;
                    if (param.args != null && param.args.length >= 1) {
                        if (param.args[0] instanceof Boolean) {
                            removing = (Boolean) param.args[0];
                        } else if (param.args[0] instanceof Integer) {
                            removing = (((Integer) param.args[0]) & Service.STOP_FOREGROUND_REMOVE) != 0;
                        }
                    }
                    if (removing) {
                        clearNavNotifsWithPrefix("fg:");
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllMethods(NotificationManager.class, "notify", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (param.args == null) return;
                    if (param.args.length == 2 && param.args[0] instanceof Integer && param.args[1] instanceof Notification) {
                        handleNotificationPosted("", (Integer) param.args[0], (Notification) param.args[1]);
                    } else if (param.args.length == 3 && param.args[1] instanceof Integer && param.args[2] instanceof Notification) {
                        String tag = (param.args[0] instanceof String) ? (String) param.args[0] : "";
                        handleNotificationPosted(tag, (Integer) param.args[1], (Notification) param.args[2]);
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedBridge.hookAllMethods(NotificationManager.class, "cancel", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (param.args == null) return;
                    if (param.args.length == 1 && param.args[0] instanceof Integer) {
                        removeNavNotif("", (Integer) param.args[0]);
                    } else if (param.args.length == 2 && param.args[1] instanceof Integer) {
                        String tag = (param.args[0] instanceof String) ? (String) param.args[0] : "";
                        removeNavNotif(tag, (Integer) param.args[1]);
                    }
                }
            });
        } catch (Throwable ignored) {}

        try {
            XposedHelpers.findAndHookMethod(NotificationManager.class, "cancelAll", new XC_MethodHook() {
                @Override
                protected void afterHookedMethod(MethodHookParam param) {
                    if (!ACTIVE_NAV_NOTIFS.isEmpty()) {
                        ACTIVE_NAV_NOTIFS.clear();
                        onNavEnded();
                    }
                }
            });
        } catch (Throwable ignored) {}
    }

    private static boolean isNavActivity(Activity act) {
        if (act == null) return false;
        String name = act.getClass().getName();
        return name.contains("NavigationActivity") || name.contains("driveabout");
    }

    private static void forceNightConfig(Activity act) {
        try {
            Resources res = act.getResources();
            Configuration cfg = new Configuration(res.getConfiguration());
            if ((cfg.uiMode & Configuration.UI_MODE_NIGHT_MASK) != Configuration.UI_MODE_NIGHT_YES) {
                cfg.uiMode = (cfg.uiMode & ~Configuration.UI_MODE_NIGHT_MASK) | Configuration.UI_MODE_NIGHT_YES;
                res.updateConfiguration(cfg, res.getDisplayMetrics());
            }
        } catch (Throwable ignored) {}
    }

    private static boolean isNavigationNotification(Notification n) {
        if (n == null) return false;
        String ch = n.getChannelId();
        if (ch != null) {
            if ("1_foreground_1".equals(ch) || "1_2".equals(ch)) return true;
            if (ch.toLowerCase(Locale.US).contains("nav")) return true;
        }
        return Notification.CATEGORY_NAVIGATION.equals(n.category);
    }

    private static void handleNotificationPosted(String tag, int id, Notification n) {
        if (!isNavigationNotification(n)) return;
        String key = (tag != null ? tag : "") + ":" + id;
        boolean wasActive = sNavActive;
        ACTIVE_NAV_NOTIFS.add(key);
        sNavActive = true;

        if (!wasActive) {
            XposedBridge.log("[MapsOLED] Navigation started (channel=" + n.getChannelId() + ", id=" + id + ")");
            syncGpsState("nav_start", true);
        }

        Runnable update = () -> {
            boolean changed = extractNavMetadataOnMain(n);
            Activity top = sTopActivity.get();
            if (top != null && !top.isFinishing() && !top.isDestroyed() && (changed || !wasActive)) {
                syncOledUi(top);
            }
        };
        if (Looper.myLooper() == Looper.getMainLooper()) {
            update.run();
        } else {
            postMain(update);
        }
    }

    private static void removeNavNotif(String tag, int id) {
        String key = (tag != null ? tag : "") + ":" + id;
        boolean removed = ACTIVE_NAV_NOTIFS.remove(key) | ACTIVE_NAV_NOTIFS.remove("fg:" + id);
        if (removed && ACTIVE_NAV_NOTIFS.isEmpty()) {
            onNavEnded();
        }
    }

    private static void clearNavNotifsWithPrefix(String prefix) {
        boolean changed = false;
        synchronized (ACTIVE_NAV_NOTIFS) {
            Iterator<String> it = ACTIVE_NAV_NOTIFS.iterator();
            while (it.hasNext()) {
                if (it.next().startsWith(prefix)) {
                    it.remove();
                    changed = true;
                }
            }
        }
        if (changed && ACTIVE_NAV_NOTIFS.isEmpty()) {
            onNavEnded();
        }
    }

    private static void onNavEnded() {
        sNavActive = false;
        sOledNavEnabled = false;
        sLastNavSig = "";
        XposedBridge.log("[MapsOLED] Navigation ended");
        syncGpsState("nav_end", false);
        postMain(() -> {
            removeMainCallbacks(TICK_TASK);
            clearNavIconBitmap();
            Activity top = sTopActivity.get();
            if (top != null && !top.isFinishing() && !top.isDestroyed()) {
                restoreWindowState(top);
                syncOledUi(top);
            }
        });
    }

    private static void clearNavIconBitmap() {
        Bitmap b = sNavIconBitmap;
        sNavIconBitmap = null;
        if (b != null && !b.isRecycled()) {
            b.recycle();
        }
    }

    private static Bitmap rasterizeDetachedIcon(Drawable d) {
        if (d == null) return null;
        try {
            int size = 128;
            Bitmap bmp = Bitmap.createBitmap(size, size, Bitmap.Config.ARGB_8888);
            Canvas c = new Canvas(bmp);
            Drawable copy = (d.getConstantState() != null) ? d.getConstantState().newDrawable().mutate() : d;
            copy.setCallback(null);
            copy.setBounds(0, 0, size, size);
            copy.setTint(0xFFE8EAED);
            copy.draw(c);
            return bmp;
        } catch (Throwable ignored) {
            return null;
        }
    }

    private static boolean extractNavMetadataOnMain(Notification n) {
        if (n == null) return false;
        try {
            Bundle ex = n.extras;
            String title = csToStr(ex != null ? ex.getCharSequence(Notification.EXTRA_TITLE) : null);
            String text  = csToStr(ex != null ? ex.getCharSequence(Notification.EXTRA_TEXT) : null);
            String sub   = csToStr(ex != null ? ex.getCharSequence(Notification.EXTRA_SUB_TEXT) : null);
            if (text.isEmpty() && ex != null) text = csToStr(ex.getCharSequence(Notification.EXTRA_BIG_TEXT));
            if (sub.isEmpty() && ex != null) sub = csToStr(ex.getCharSequence(Notification.EXTRA_INFO_TEXT));

            Drawable iconDr = null;
            Context ctx = sAppContext;
            if (ctx != null) {
                Icon li = n.getLargeIcon();
                if (li != null) {
                    try { iconDr = li.loadDrawable(ctx); } catch (Throwable ignored) {}
                }
                if (iconDr == null) {
                    Icon si = n.getSmallIcon();
                    if (si != null) {
                        try { iconDr = si.loadDrawable(ctx); } catch (Throwable ignored) {}
                    }
                }
            }

            if ((title.isEmpty() || text.isEmpty() || iconDr == null) && ctx != null) {
                android.widget.RemoteViews rvs = (n.bigContentView != null) ? n.bigContentView : n.contentView;
                if (rvs != null) {
                    try {
                        FrameLayout dummy = new FrameLayout(ctx);
                        View rv = rvs.apply(ctx, dummy);
                        List<TextEntry> entries = new ArrayList<>(6);
                        Drawable[] rvIcon = new Drawable[1];
                        collectRemoteViewContent(rv, entries, rvIcon);
                        if (!entries.isEmpty()) {
                            int bestIdx = 0;
                            float bestSz = -1f;
                            for (int i = 0; i < entries.size(); i++) {
                                if (entries.get(i).sizePx > bestSz) {
                                    bestSz = entries.get(i).sizePx;
                                    bestIdx = i;
                                }
                            }
                            if (title.isEmpty()) {
                                title = entries.remove(bestIdx).text;
                            }
                            for (TextEntry te : entries) {
                                if (te.text.equals(title)) continue;
                                if (text.isEmpty()) text = te.text;
                                else if (sub.isEmpty() && !te.text.equals(text)) sub = te.text;
                            }
                        }
                        if (iconDr == null && rvIcon[0] != null) iconDr = rvIcon[0];
                    } catch (Throwable ignored) {}
                }
            }

            if (title.isEmpty() && n.tickerText != null) {
                title = n.tickerText.toString().trim();
            }

            String sig = title + "|" + text + "|" + sub;
            boolean changed = !sig.equals(sLastNavSig) || (iconDr != null && sNavIconBitmap == null);
            sLastNavSig = sig;
            if (!title.isEmpty()) sNavTitle = title;
            sNavText = text;
            sNavSub = sub;
            if (iconDr != null && (changed || sNavIconBitmap == null)) {
                Bitmap nextBmp = rasterizeDetachedIcon(iconDr);
                if (nextBmp != null) {
                    clearNavIconBitmap();
                    sNavIconBitmap = nextBmp;
                }
            }
            return changed;
        } catch (Throwable ignored) {
            return false;
        }
    }

    private static final class TextEntry {
        final String text;
        final float sizePx;
        TextEntry(String t, float s) {
            this.text = t;
            this.sizePx = s;
        }
    }

    private static boolean isActionNoise(String s) {
        String lc = s.toLowerCase(Locale.US);
        return lc.equals("exit navigation") || lc.equals("exit") || lc.equals("mute")
                || lc.equals("unmute") || lc.equals("re-center") || lc.equals("recenter")
                || lc.equals("maps") || lc.equals("google maps");
    }

    private static void collectRemoteViewContent(View v, List<TextEntry> out, Drawable[] iconOut) {
        if (v == null || v.getVisibility() != View.VISIBLE) return;
        if (v instanceof Button) return;
        if (v instanceof TextView) {
            TextView tv = (TextView) v;
            CharSequence cs = tv.getText();
            if (cs != null) {
                String s = cs.toString().trim();
                if (!s.isEmpty() && !isActionNoise(s) && out.size() < 6) {
                    out.add(new TextEntry(s, tv.getTextSize()));
                }
            }
        } else if (v instanceof ImageView && iconOut[0] == null) {
            Drawable d = ((ImageView) v).getDrawable();
            if (d != null) iconOut[0] = d;
        } else if (v instanceof ViewGroup) {
            ViewGroup vg = (ViewGroup) v;
            int n = vg.getChildCount();
            for (int i = 0; i < n; i++) {
                collectRemoteViewContent(vg.getChildAt(i), out, iconOut);
            }
        }
    }

    private static String csToStr(CharSequence cs) {
        return (cs == null) ? "" : cs.toString().trim();
    }

    // --- Coalesced Atomic IPC State Writer for Root inotifyd GPS Helper ---

    private static void syncGpsState(String reason, boolean forceWrite) {
        boolean wantOn = !STARTED_ACTIVITIES.isEmpty() || sNavActive;
        String target = wantOn ? "ON" : "OFF";
        if (!forceWrite && target.equals(sLastGpsState)) return;
        sLastGpsState = target;

        Context ctx = sAppContext;
        if (ctx == null) return;
        PENDING_IPC.set(target + " " + Process.myPid() + " " + reason + "\n");

        getIpcExecutor().execute(() -> {
            String payload = PENDING_IPC.getAndSet(null);
            if (payload == null) return;
            try {
                File dir = new File(ctx.getFilesDir(), "maps_oled_ipc");
                if (!dir.exists()) dir.mkdirs();
                File tmp = new File(dir, "gps.state.tmp");
                File dst = new File(dir, "gps.state");
                try (FileOutputStream fos = new FileOutputStream(tmp, false)) {
                    fos.write(payload.getBytes(StandardCharsets.UTF_8));
                    fos.flush();
                }
                if (!tmp.renameTo(dst)) {
                    try (FileOutputStream fos = new FileOutputStream(dst, false)) {
                        fos.write(payload.getBytes(StandardCharsets.UTF_8));
                        fos.flush();
                    }
                    tmp.delete();
                }
            } catch (Throwable t) {
                logOnce("IPC write err: " + t);
            }
        });
    }

    // --- Power-Saving Monochrome OLED Navigation Overlay ---

    private static View findTaggedView(Activity act, String tag) {
        if (act == null || act.getWindow() == null) return null;
        View decor = act.getWindow().getDecorView();
        return (decor != null) ? decor.findViewWithTag(tag) : null;
    }

    private static void detachOledViews(Activity act) {
        if (act == null || act.getWindow() == null) return;
        View decor = act.getWindow().getDecorView();
        if (!(decor instanceof ViewGroup)) return;
        ViewGroup root = (ViewGroup) decor;

        View pill = root.findViewWithTag(TAG_PILL);
        if (pill != null) {
            pill.setOnTouchListener(null);
            pill.setOnClickListener(null);
            root.removeView(pill);
        }
        View ov = root.findViewWithTag(TAG_OVERLAY);
        if (ov != null) {
            ImageView iv = ov.findViewWithTag("s22_oled_icon");
            if (iv != null) iv.setImageDrawable(null);
            View bBtn = ov.findViewWithTag("s22_oled_bright");
            if (bBtn != null) bBtn.setOnClickListener(null);
            ov.setOnClickListener(null);
            root.removeView(ov);
        }
    }

    private static void syncOledUi(Activity act) {
        if (act == null || act.isFinishing() || act.isDestroyed()) return;
        Window win = act.getWindow();
        if (win == null) return;
        View decor = win.getDecorView();
        if (!(decor instanceof FrameLayout)) return;
        FrameLayout root = (FrameLayout) decor;

        boolean showPill = sNavActive && !sInPip;
        boolean showOverlay = sNavActive && !sInPip && sOledNavEnabled;

        TextView pill = (TextView) root.findViewWithTag(TAG_PILL);
        if (showPill && pill == null) {
            pill = buildTogglePill(act);
            root.addView(pill);
        }
        if (pill != null) {
            pill.setVisibility((showPill && !showOverlay) ? View.VISIBLE : View.GONE);
            if (showPill && !showOverlay) pill.bringToFront();
        }

        FrameLayout overlay = (FrameLayout) root.findViewWithTag(TAG_OVERLAY);
        if (showOverlay && overlay == null) {
            overlay = buildOledOverlay(act);
            root.addView(overlay);
        }
        if (overlay != null) {
            overlay.setVisibility(showOverlay ? View.VISIBLE : View.GONE);
            if (showOverlay) {
                updateOverlayContent(overlay);
                updateStatusHeader(overlay);
                overlay.bringToFront();
                applyOledWindowState(act);
                removeMainCallbacks(TICK_TASK);
                postMainDelayed(TICK_TASK, 60_000L);
            } else {
                removeMainCallbacks(TICK_TASK);
            }
        }
    }

    private static TextView buildTogglePill(Activity act) {
        TextView tv = new TextView(act);
        tv.setTag(TAG_PILL);
        tv.setText("OLED");
        tv.setTextColor(0xFFD0D4DC);
        tv.setTextSize(TypedValue.COMPLEX_UNIT_SP, 11f);
        tv.setTypeface(Typeface.DEFAULT_BOLD);
        tv.setGravity(Gravity.CENTER);
        tv.setPadding(dp(12), dp(8), dp(12), dp(8));

        GradientDrawable bg = new GradientDrawable();
        bg.setColor(OLED_BLACK);
        bg.setCornerRadius(dp(18));
        bg.setStroke(Math.max(2, Math.round(sStrokePx)), BORDER_COLOR);
        tv.setBackground(bg);

        int gravity = (sPillOnLeft ? Gravity.START : Gravity.END)
                | (sPillY >= 0f ? Gravity.TOP : Gravity.CENTER_VERTICAL);
        FrameLayout.LayoutParams lp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                gravity);
        if (sPillOnLeft) lp.leftMargin = dp(10);
        else lp.rightMargin = dp(10);
        if (sPillY >= 0f) lp.topMargin = Math.round(sPillY);
        tv.setLayoutParams(lp);
        tv.setElevation(dp(12));

        final WeakReference<Activity> actRef = new WeakReference<>(act);
        final int touchSlop = ViewConfiguration.get(act).getScaledTouchSlop();

        tv.setOnTouchListener(new View.OnTouchListener() {
            private float downRawX, downRawY, startX, startY;
            private boolean dragging;

            @Override
            public boolean onTouch(View v, MotionEvent ev) {
                View parent = (View) v.getParent();
                if (parent == null) return false;
                switch (ev.getActionMasked()) {
                    case MotionEvent.ACTION_DOWN:
                        downRawX = ev.getRawX();
                        downRawY = ev.getRawY();
                        startX = v.getX();
                        startY = v.getY();
                        dragging = false;
                        return true;
                    case MotionEvent.ACTION_MOVE:
                        float dx = ev.getRawX() - downRawX;
                        float dy = ev.getRawY() - downRawY;
                        if (!dragging && (Math.abs(dx) > touchSlop || Math.abs(dy) > touchSlop)) {
                            dragging = true;
                        }
                        if (dragging) {
                            float nx = Math.max(dp(6), Math.min(parent.getWidth() - v.getWidth() - dp(6), startX + dx));
                            float ny = Math.max(dp(90), Math.min(parent.getHeight() - v.getHeight() - dp(120), startY + dy));
                            v.setX(nx);
                            v.setY(ny);
                        }
                        return true;
                    case MotionEvent.ACTION_UP:
                        if (!dragging) {
                            sOledNavEnabled = true;
                            syncOledUi(actRef.get());
                        } else {
                            float centerX = v.getX() + v.getWidth() * 0.5f;
                            sPillOnLeft = centerX < (parent.getWidth() * 0.5f);
                            sPillY = v.getY();
                            float snapX = sPillOnLeft ? dp(10) : (parent.getWidth() - v.getWidth() - dp(10));
                            v.animate().x(snapX).setDuration(140L).start();
                        }
                        return true;
                    case MotionEvent.ACTION_CANCEL:
                        return true;
                }
                return false;
            }
        });
        return tv;
    }

    private static FrameLayout buildOledOverlay(Activity act) {
        final WeakReference<Activity> actRef = new WeakReference<>(act);

        FrameLayout ov = new FrameLayout(act);
        ov.setTag(TAG_OVERLAY);
        ov.setBackgroundColor(OLED_BLACK);
        ov.setClickable(true);
        ov.setFocusable(true);
        ov.setElevation(dp(24));
        ov.setLayoutParams(new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT));

        TextView statusTv = new TextView(act);
        statusTv.setTag("s22_oled_status");
        statusTv.setTextColor(0xFF8E94A0);
        statusTv.setTextSize(TypedValue.COMPLEX_UNIT_SP, 13f);
        statusTv.setTypeface(Typeface.DEFAULT_BOLD);
        FrameLayout.LayoutParams sLp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.TOP | Gravity.START);
        sLp.topMargin = dp(58);
        sLp.leftMargin = dp(20);
        statusTv.setLayoutParams(sLp);
        ov.addView(statusTv);

        TextView brightBtn = new TextView(act);
        brightBtn.setTag("s22_oled_bright");
        brightBtn.setText(getBrightLabel());
        brightBtn.setTextColor(0xFFA8B0BC);
        brightBtn.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f);
        brightBtn.setTypeface(Typeface.DEFAULT_BOLD);
        brightBtn.setPadding(dp(14), dp(8), dp(14), dp(8));
        GradientDrawable bBg = new GradientDrawable();
        bBg.setColor(OLED_BLACK);
        bBg.setCornerRadius(dp(18));
        bBg.setStroke(Math.max(2, Math.round(sStrokePx)), BORDER_COLOR);
        brightBtn.setBackground(bBg);
        FrameLayout.LayoutParams bLp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.TOP | Gravity.END);
        bLp.topMargin = dp(52);
        bLp.rightMargin = dp(18);
        brightBtn.setLayoutParams(bLp);
        brightBtn.setOnClickListener(v -> {
            sBrightStep = (sBrightStep + 1) % 3;
            brightBtn.setText(getBrightLabel());
            applyOledWindowState(actRef.get());
        });
        ov.addView(brightBtn);

        LinearLayout center = new LinearLayout(act);
        center.setTag("s22_oled_center");
        center.setOrientation(LinearLayout.VERTICAL);
        center.setGravity(Gravity.CENTER_HORIZONTAL);
        center.setPadding(dp(28), 0, dp(28), 0);
        center.setLayoutParams(new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.CENTER));

        ImageView icon = new ImageView(act);
        icon.setTag("s22_oled_icon");
        icon.setScaleType(ImageView.ScaleType.FIT_CENTER);
        LinearLayout.LayoutParams iLp = new LinearLayout.LayoutParams(dp(92), dp(92));
        iLp.bottomMargin = dp(22);
        icon.setLayoutParams(iLp);
        center.addView(icon);

        TextView title = new TextView(act);
        title.setTag("s22_oled_title");
        title.setTextColor(0xFFE8EAED);
        title.setTextSize(TypedValue.COMPLEX_UNIT_SP, 30f);
        title.setTypeface(Typeface.DEFAULT_BOLD);
        title.setGravity(Gravity.CENTER);
        center.addView(title);

        TextView detail = new TextView(act);
        detail.setTag("s22_oled_detail");
        detail.setTextColor(0xFFA8B0BC);
        detail.setTextSize(TypedValue.COMPLEX_UNIT_SP, 19f);
        detail.setGravity(Gravity.CENTER);
        LinearLayout.LayoutParams dLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT);
        dLp.topMargin = dp(12);
        detail.setLayoutParams(dLp);
        center.addView(detail);

        ov.addView(center);

        LinearLayout bottom = new LinearLayout(act);
        bottom.setOrientation(LinearLayout.VERTICAL);
        bottom.setGravity(Gravity.CENTER_HORIZONTAL);
        FrameLayout.LayoutParams botLp = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT,
                Gravity.BOTTOM | Gravity.CENTER_HORIZONTAL);
        botLp.bottomMargin = dp(42);
        bottom.setLayoutParams(botLp);

        TextView eta = new TextView(act);
        eta.setTag("s22_oled_eta");
        eta.setTextColor(0xFFD0D4DC);
        eta.setTextSize(TypedValue.COMPLEX_UNIT_SP, 15f);
        eta.setTypeface(Typeface.DEFAULT_BOLD);
        eta.setGravity(Gravity.CENTER);
        eta.setPadding(dp(18), dp(10), dp(18), dp(10));
        GradientDrawable eBg = new GradientDrawable();
        eBg.setColor(OLED_BLACK);
        eBg.setCornerRadius(dp(22));
        eBg.setStroke(Math.max(2, Math.round(sStrokePx)), BORDER_COLOR);
        eta.setBackground(eBg);
        bottom.addView(eta);

        TextView hint = new TextView(act);
        hint.setTag("s22_oled_hint");
        hint.setText("Double-tap anywhere to exit OLED Nav");
        hint.setTextColor(0xFF4A4E5A);
        hint.setTextSize(TypedValue.COMPLEX_UNIT_SP, 12f);
        hint.setGravity(Gravity.CENTER);
        LinearLayout.LayoutParams hLp = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT,
                ViewGroup.LayoutParams.WRAP_CONTENT);
        hLp.topMargin = dp(14);
        hint.setLayoutParams(hLp);
        bottom.addView(hint);

        ov.addView(bottom);

        ov.setOnClickListener(v -> {
            long now = SystemClock.uptimeMillis();
            if (now - sLastOverlayTapMs <= 450L) {
                sLastOverlayTapMs = 0L;
                sOledNavEnabled = false;
                removeMainCallbacks(TICK_TASK);
                Activity a = actRef.get();
                restoreWindowState(a);
                syncOledUi(a);
            } else {
                sLastOverlayTapMs = now;
                hint.setTextColor(0xFFA8B0BC);
                hint.postDelayed(() -> hint.setTextColor(0xFF4A4E5A), 600L);
            }
        });
        return ov;
    }

    private static void updateStatusHeader(FrameLayout ov) {
        TextView tv = ov.findViewWithTag("s22_oled_status");
        if (tv == null) return;
        String timeStr = new SimpleDateFormat("HH:mm", Locale.getDefault()).format(new Date());
        String batStr = "";
        Context ctx = sAppContext;
        if (ctx != null) {
            try {
                Intent bi = ctx.registerReceiver(null, new IntentFilter(Intent.ACTION_BATTERY_CHANGED));
                if (bi != null) {
                    int lvl = bi.getIntExtra(BatteryManager.EXTRA_LEVEL, -1);
                    int scale = bi.getIntExtra(BatteryManager.EXTRA_SCALE, 100);
                    if (lvl >= 0 && scale > 0) {
                        batStr = "  •  " + Math.round((lvl * 100f) / scale) + "%";
                    }
                }
            } catch (Throwable ignored) {}
        }
        tv.setText(timeStr + batStr);
    }

    private static void updateOverlayContent(FrameLayout ov) {
        ImageView icon = ov.findViewWithTag("s22_oled_icon");
        TextView title = ov.findViewWithTag("s22_oled_title");
        TextView detail = ov.findViewWithTag("s22_oled_detail");
        TextView eta = ov.findViewWithTag("s22_oled_eta");

        if (title != null) title.setText(sNavTitle.isEmpty() ? "Navigating..." : sNavTitle);
        if (detail != null) {
            detail.setText(sNavText);
            detail.setVisibility(sNavText.isEmpty() ? View.GONE : View.VISIBLE);
        }
        if (eta != null) {
            eta.setText(sNavSub);
            eta.setVisibility(sNavSub.isEmpty() ? View.GONE : View.VISIBLE);
        }
        if (icon != null) {
            Bitmap bmp = sNavIconBitmap;
            if (bmp != null && !bmp.isRecycled()) {
                icon.setImageBitmap(bmp);
                icon.setVisibility(View.VISIBLE);
            } else {
                icon.setImageDrawable(null);
                icon.setVisibility(View.GONE);
            }
        }
    }

    private static String getBrightLabel() {
        if (sBrightStep == 0) return "DIM";
        if (sBrightStep == 1) return "MID";
        return "AUTO";
    }

    private static void applyOledWindowState(Activity act) {
        if (act == null || act.getWindow() == null) return;
        try {
            Window w = act.getWindow();
            WindowManager.LayoutParams lp = w.getAttributes();
            if (!SAVED_WIN_STATES.containsKey(act)) {
                boolean hadKeep = (lp.flags & WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON) != 0;
                SAVED_WIN_STATES.put(act, new SavedWinState(lp.screenBrightness, hadKeep));
            }
            if (sBrightStep == 0) lp.screenBrightness = 0.06f;
            else if (sBrightStep == 1) lp.screenBrightness = 0.22f;
            else lp.screenBrightness = WindowManager.LayoutParams.BRIGHTNESS_OVERRIDE_NONE;
            w.setAttributes(lp);
            w.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        } catch (Throwable ignored) {}
    }

    private static void restoreWindowState(Activity act) {
        if (act == null || act.getWindow() == null) return;
        SavedWinState saved = SAVED_WIN_STATES.remove(act);
        if (saved == null) return;
        try {
            Window w = act.getWindow();
            WindowManager.LayoutParams lp = w.getAttributes();
            lp.screenBrightness = saved.brightness;
            w.setAttributes(lp);
            if (!saved.hadKeepScreenOn) {
                w.clearFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
            }
        } catch (Throwable ignored) {}
    }
}
