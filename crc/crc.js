function save_polynomial()
{
    const polynomial_field = document.getElementById("polynomial_input_field");
    const polynomial_recap = document.getElementById("polynomial_recap_field");
    const polynomial_degree_field = document.getElementById("polynomial_input_degree");
    const start_button = document.getElementById("button_start");

    const degree = parseInt(polynomial_degree_field.value);
    
    const regex = /0[xX][0-9a-fA-F]+/;

    if (regex.test(polynomial_field.value))
    {
        let coefs = hex2arr(polynomial_field.value);
        
        if (coefs.length < degree)
        {
            let previous_size = coefs.length;
            coefs.length = degree+1;
            coefs.fill(0, previous_size, degree);
            coefs[degree] = 1;
        }
        
        let polynomial_text_elems = [
            coefs[0]?"1":"0"
        ];
        let idx = 1;
        
        for (let i = 1 ; i < coefs.length ; i++)
        {
            if (coefs[i])
                polynomial_text_elems[idx++]="x^"+i;
            
        }
        console.log(coefs.join())
        console.log(polynomial_text_elems.join())
        let polynomial_text = polynomial_text_elems.reverse().join("+");
        polynomial_recap.textContent = polynomial_text;
    }
    else
    {
        polynomial_recap.textContent = polynomial_field.value;
    }

    start_button.disabled=false;
}

function int2bit(value, bits)
{
    let tab = [];
    
    if (bits < Math.log2(value))
    {
        bits = Math.floor(Math.log2(value)) + 1;
    }
        
        
    let idx = bits-1;

    while (idx != -1)
    {
        tab[idx] = value % 2;
        value >>= 1;
        idx -=1;
    }
    return tab;
}

function hex2arr(poly_hex)
{
    const regex = /0[xX][0-9a-fA-F]+/;

    if (!regex.test(poly_hex))
    {
        throw Error("Invalid hexadecimal value");
    }

    let dec_value = Number(poly_hex);
    console.log(dec_value);
    let coefs = [];
    let idx = 0;
    while (dec_value > 0)
    {
        coefs[idx] = dec_value % 2;
        dec_value >>= 1;
        idx++;
    }
    return coefs;
}

function poly2arr(poly_str)
{
    let components = poly_str.split("+");
    let deg = 0;
    let coeffs = {};
    for (let comp of components)
    {
        if (comp.length == 1) // 1
        {
            coeffs[0] = 1;
        }
        else
        {
            splt = comp.split("^");
            deg = Math.max(deg, parseInt(splt[1]));
            coeffs[splt[1]] = 1;
        }
    }
            
    let tab = Array(deg+1);
    tab.fill(0);
    for (let coef of Object.keys(coeffs))
    {
        tab[deg - parseInt(coef)] = 1;
    }

    return tab;
}

function convert_poly()
{
    const polynomial_recap = document.getElementById("polynomial_recap_field");
    const polynomial_tab = document.getElementById("polynomial_tab_field");
    tab = poly2arr(polynomial_recap.textContent);
    polynomial_tab.textContent = tab.join()
}

/* ==========================================================================
   CRC distance spectrum -- JS port of the MATLAB script, up to CRC-32.

   The CRC code [N=K+m, K] has G = [I_K | P^T] and H = [P | I_m], where
   column j of P is the CRC of the unit message e_j, i.e. x^(m+j) mod g(x).

   A full weight distribution costs 2^min(m,K), and there is no way below
   that, so we enumerate whichever side is smaller:

     m <= K   enumerate the 2^m codewords of the dual code, then MacWilliams
              A(x) = 2^(-m) sum_i B_i (1+x)^(N-i) (1-x)^i     [what MATLAB does]
     K <  m   enumerate the 2^K codewords of the code itself; that IS A, no
              transform needed.

   Both sides run the same kernel: walk the 2^d vectors in Gray-code order so
   each step XORs a single row into an accumulator. The walk is split across
   Web Workers by fixing the high bits of the index.

   MacWilliams is done in BigInt, so A is exact and the MATLAB cleanup line
   "A(abs(A)<1e-5) = 0" is not needed -- at N=96 the intermediate terms reach
   ~1e28 while A_4 is a few hundred, so a float threshold is doing real work.
   ========================================================================== */

const CRC_MAX_DEGREE    = 32;   /* register is a 32-bit int */
const CRC_MAX_ENUM_BITS = 32;   /* 2^32 steps ~ 14 s / core */

/* ---- bit helpers -------------------------------------------------------- */

function popcount32(x) {
    x = x - ((x >>> 1) & 0x55555555);
    x = (x & 0x33333333) + ((x >>> 2) & 0x33333333);
    x = (x + (x >>> 4)) & 0x0f0f0f0f;
    return (x * 0x01010101) >>> 24;
}

/* r <- x*r mod g(x); g given by its low m bits, the leading x^m implicit */
function xtimes(r, polyLow, m) {
    const carry = (r >>> (m - 1)) & 1;
    r = (r << 1) >>> 0;
    if (m < 32) r = r & ((1 << m) - 1);
    if (carry) r = (r ^ polyLow) >>> 0;
    return r >>> 0;
}

/* cols[j] = CRC of the unit message e_j = x^(m+j) mod g(x), m bits wide */
function crcUnitParities(polyLow, m, K) {
    const cols = new Uint32Array(K);
    let r = 1;
    for (let t = 0; t < m; t++) r = xtimes(r, polyLow, m);
    for (let j = 0; j < K; j++) {
        cols[j] = r;
        r = xtimes(r, polyLow, m);
    }
    return cols;
}

/* row i of P as a K-bit vector: m rows of W = ceil(K/32) words */
function packParityRows(cols, m, K) {
    const W = (K + 31) >>> 5;
    const rows = new Uint32Array(m * W);
    for (let j = 0; j < K; j++) {
        const c = cols[j];
        for (let i = 0; i < m; i++) {
            if ((c >>> i) & 1) rows[i * W + (j >>> 5)] |= (1 << (j & 31));
        }
    }
    return rows;
}

/* ---- the enumeration kernel ---------------------------------------------
   Counts, over every vector z in F_2^d whose top (d - dLow) bits equal
   `prefix`, the pairs (wt(z), wt(z*Rows)) and bins their sum.  `rows` is d
   rows of W = ceil(L/32) words.  Stringified into the Worker, so it must
   stay self-contained apart from popcount32.
   ------------------------------------------------------------------------ */
function crcChunkKernel(rows, d, L, N, dLow, prefix, onProgress) {
    var W = (L + 31) >>> 5;
    var B = new Float64Array(N + 1);
    var acc = new Uint32Array(W);
    var wu = 0, wa = 0, b, w, k, base;

    /* fold the fixed high bits in once */
    for (b = 0; b < d - dLow; b++) {
        if ((prefix >>> b) & 1) {
            wu++;
            base = (dLow + b) * W;
            for (w = 0; w < W; w++) acc[w] ^= rows[base + w];
        }
    }
    for (w = 0; w < W; w++) wa += popcount32(acc[w]);
    B[wu + wa]++;                                   /* the low-bits-zero word */

    var end = Math.pow(2, dLow);
    var BLOCK = 1 << 22;                            /* progress granularity */
    var g = 1, stop, low, u = 0;

    if (W === 1) {
        var r0 = new Uint32Array(dLow);
        for (k = 0; k < dLow; k++) r0[k] = rows[k];
        var a0 = acc[0];
        while (g < end) {
            stop = Math.min(end, g + BLOCK);
            for (; g < stop; g++) {
                low = g & -g;
                k = 31 - Math.clz32(low);
                if (u & low) { u ^= low; wu--; } else { u ^= low; wu++; }
                a0 ^= r0[k];
                B[wu + popcount32(a0)]++;
            }
            if (onProgress) onProgress(g);
        }
    } else if (W === 2) {
        var q0 = new Uint32Array(dLow), q1 = new Uint32Array(dLow);
        for (k = 0; k < dLow; k++) { q0[k] = rows[k * 2]; q1[k] = rows[k * 2 + 1]; }
        var c0 = acc[0], c1 = acc[1];
        while (g < end) {
            stop = Math.min(end, g + BLOCK);
            for (; g < stop; g++) {
                low = g & -g;
                k = 31 - Math.clz32(low);
                if (u & low) { u ^= low; wu--; } else { u ^= low; wu++; }
                c0 ^= q0[k]; c1 ^= q1[k];
                B[wu + popcount32(c0) + popcount32(c1)]++;
            }
            if (onProgress) onProgress(g);
        }
    } else {
        while (g < end) {
            stop = Math.min(end, g + BLOCK);
            for (; g < stop; g++) {
                low = g & -g;
                k = 31 - Math.clz32(low);
                if (u & low) { u ^= low; wu--; } else { u ^= low; wu++; }
                base = k * W;
                wa = 0;
                for (w = 0; w < W; w++) {
                    acc[w] ^= rows[base + w];
                    wa += popcount32(acc[w]);
                }
                B[wu + wa]++;
            }
            if (onProgress) onProgress(g);
        }
    }
    return B;
}

/* ---- worker pool --------------------------------------------------------- */

function crcWorkerSource() {
    return popcount32.toString() + "\n" + crcChunkKernel.toString() + "\n" +
        "self.onmessage=function(ev){var j=ev.data;" +
        "var B=crcChunkKernel(new Uint32Array(j.rows),j.d,j.L,j.N,j.dLow,j.prefix," +
        "function(done){self.postMessage({type:'progress',done:done});});" +
        "self.postMessage({type:'done',B:B.buffer},[B.buffer]);};";
}

/* Splits 2^d across workers by fixing the high bits. `control.cancel()`
   terminates the pool. Resolves with the merged weight distribution. */
function enumerateWeights(rows, d, L, N, onProgress, control) {
    const total = Math.pow(2, d);

    /* small enough that the pool would cost more than the work */
    if (total <= (1 << 20) || typeof Worker === "undefined") {
        return new Promise(function (resolve) {
            resolve(crcChunkKernel(rows, d, L, N, d, 0, null));
        });
    }

    let nWorkers = 4;
    try {
        nWorkers = Math.max(1, Math.min(navigator.hardwareConcurrency || 4, 16));
    } catch (e) { /* keep the default */ }

    /* enough chunks to balance, and never more than 30 low bits so the Gray
       index stays a positive int32 */
    let pHigh = 0;
    while ((1 << pHigh) < nWorkers * 4 && pHigh < d) pHigh++;
    if (d - pHigh > 30) pHigh = d - 30;
    const dLow = d - pHigh;
    const nChunks = Math.pow(2, pHigh);
    const chunkSteps = Math.pow(2, dLow);

    return new Promise(function (resolve, reject) {
        const url = URL.createObjectURL(
            new Blob([crcWorkerSource()], { type: "text/javascript" }));
        const pool = [];
        const B = new Float64Array(N + 1);
        const partial = new Float64Array(nWorkers);
        let nextChunk = 0, doneChunks = 0, finished = false;

        function cleanup() {
            for (const wk of pool) wk.terminate();
            URL.revokeObjectURL(url);
        }
        function fail(e) {
            if (finished) return;
            finished = true;
            cleanup();
            reject(e);
        }
        if (control) control.cancel = function () {
            fail(new Error("cancelled"));
        };

        function report() {
            if (!onProgress) return;
            let done = doneChunks * chunkSteps;
            for (let i = 0; i < partial.length; i++) done += partial[i];
            onProgress(done, total);
        }

        function dispatch(wk, slot) {
            if (nextChunk >= nChunks) return false;
            const prefix = nextChunk++;
            partial[slot] = 0;
            wk.postMessage({
                rows: rows.buffer.slice(0), d: d, L: L, N: N,
                dLow: dLow, prefix: prefix
            });
            return true;
        }

        try {
            for (let s = 0; s < Math.min(nWorkers, nChunks); s++) {
                const wk = new Worker(url);
                const slot = s;
                wk.onerror = function (e) { fail(new Error("worker: " + e.message)); };
                wk.onmessage = function (ev) {
                    if (finished) return;
                    if (ev.data.type === "progress") {
                        partial[slot] = ev.data.done;
                        report();
                        return;
                    }
                    const part = new Float64Array(ev.data.B);
                    for (let i = 0; i <= N; i++) B[i] += part[i];
                    doneChunks++;
                    partial[slot] = 0;
                    report();
                    if (!dispatch(wk, slot) && doneChunks === nChunks) {
                        finished = true;
                        cleanup();
                        resolve(B);
                    }
                };
                pool.push(wk);
            }
            for (let s = 0; s < pool.length; s++) dispatch(pool[s], s);
        } catch (e) {
            cleanup();
            /* no Worker available (some file:// setups): run in-thread */
            resolve(crcChunkKernel(rows, d, L, N, d, 0, null));
        }
    });
}

/* ---- MacWilliams transform, exact ---------------------------------------- */

/* S(x) = sum_i B_i (1-x)^i (1+x)^(N-i) in O(N^2) with
      Q_j = (1-x)^j                             = Q_{j-1} * (1-x)
      P_j = sum_{i<=j} B_i (1-x)^i (1+x)^(j-i)  = P_{j-1} * (1+x) + B_j * Q_j
   so no binomials and no convolution are needed. */
function macwilliams(B, N, m) {
    const P = [BigInt(B[0])];
    const Q = [1n];

    for (let j = 1; j <= N; j++) {
        Q.push(0n);
        for (let k = j; k >= 1; k--) Q[k] = Q[k] - Q[k - 1];      /* *= (1-x) */

        P.push(0n);
        for (let k = j; k >= 1; k--) P[k] = P[k] + P[k - 1];      /* *= (1+x) */

        const Bj = BigInt(B[j]);
        if (Bj !== 0n) for (let k = 0; k <= j; k++) P[k] += Bj * Q[k];
    }

    const denom = 1n << BigInt(m);
    return P.map(function (v) {
        if (v % denom !== 0n) throw new Error("MacWilliams: non-integral A_w");
        return v / denom;
    });
}

/* ---- top level ----------------------------------------------------------- */

function crcPlan(m, K) {
    const dual = m <= K;
    const d = dual ? m : K;
    const L = dual ? K : m;
    const W = (L + 31) >>> 5;
    const steps = Math.pow(2, d);
    /* measured ~3.1e8 steps/s per core at W<=2, falling off ~1/W beyond */
    const rate = 3.1e8 * (W <= 2 ? 1 : 2 / W);
    let cores = 4;
    try { cores = Math.min(navigator.hardwareConcurrency || 4, 16); } catch (e) {}
    if (steps <= (1 << 20)) cores = 1;
    return {
        dual: dual, d: d, L: L, W: W, steps: steps,
        seconds: steps / (rate * cores)
    };
}

function crcSpectrumAsync(polyLow, m, K, onProgress, control) {
    const N = K + m;
    const cols = crcUnitParities(polyLow, m, K);
    const plan = crcPlan(m, K);

    function finish(A, B, mode) {
        let dmin = -1;
        for (let w = 1; w <= N; w++) if (A[w] !== 0n) { dmin = w; break; }
        let total = 0n;
        for (let w = 0; w <= N; w++) total += A[w];
        if (total !== (1n << BigInt(K)))
            throw new Error("spectrum sums to " + total + ", expected 2^" + K);
        return { N: N, K: K, m: m, A: A, B: B, dmin: dmin,
                 Admin: dmin < 0 ? 0n : A[dmin], mode: mode, plan: plan };
    }

    if (plan.dual) {
        const rows = packParityRows(cols, m, K);
        return enumerateWeights(rows, m, K, N, onProgress, control)
            .then(function (B) {
                let sum = 0;
                for (let i = 0; i <= N; i++) sum += B[i];
                if (sum !== Math.pow(2, m))
                    throw new Error("dual enumeration visited " + sum + " words");
                return finish(macwilliams(B, N, m), B, "dual, 2^" + m + " codewords");
            });
    }

    /* K < m: the code itself is the cheaper side, and gives A directly */
    return enumerateWeights(new Uint32Array(cols), K, m, N, onProgress, control)
        .then(function (Af) {
            const A = new Array(N + 1);
            for (let w = 0; w <= N; w++) A[w] = BigInt(Af[w]);
            return finish(A, null, "direct, 2^" + K + " codewords");
        });
}

/* ==========================================================================
   Input parsing + page glue
   ========================================================================== */

/* "0x04C11DB7", "0x104C11DB7", a bit string, or "x^32+x^26+...+1"
   -> the low m bits of g(x); the leading x^m is implicit either way */
function polyLowFromInput(str, m) {
    str = String(str).trim();
    let v;

    if (/^0[xX][0-9a-fA-F]+$/.test(str)) {
        v = parseInt(str.slice(2), 16);
    } else if (/^[01]+$/.test(str)) {
        v = parseInt(str, 2);
    } else {
        v = 0;
        for (const term of str.split("+")) {
            const t = term.trim().toLowerCase();
            let deg;
            if (t === "1") deg = 0;
            else if (t === "x") deg = 1;
            else {
                const mm = /^x\^(\d+)$/.exec(t);
                if (!mm) throw new Error("cannot parse term \"" + term + "\"");
                deg = parseInt(mm[1], 10);
            }
            if (deg > m) throw new Error("term x^" + deg + " exceeds the CRC size " + m);
            if (deg < m) v = (v ^ (1 << deg)) >>> 0;      /* x^m is implicit */
        }
        return v >>> 0;
    }
    if (!isFinite(v)) throw new Error("polynomial value out of range");
    return (m >= 32 ? v : (v & ((1 << m) - 1))) >>> 0;    /* drop x^m if written */
}

let spectrumResult = null;
let spectrumControl = null;

function set_running(running) {
    document.getElementById("button_start").disabled = running;
    document.getElementById("button_cancel").disabled = !running;
}

/* ---- language and colour theme -------------------------------------------
   Shared with the rest of the site: 'site-lang' (en|fr) and 'site-theme'
   (auto|light|dark) in localStorage, written only when the visitor clicks.
   Theme: no data-theme on <html> means 'auto' (crc.css then follows the OS);
   data-theme="light|dark" forces it. index.html applies it before first paint.
   The --plot-* tokens in crc.css follow, so the plot is redrawn on change.
   ------------------------------------------------------------------------ */

const I18N = {
    en: {
        title: "CRC distance spectrum",
        subtitle: "Weight distribution of the code formed by a message and its CRC",
        langLabel: "Language",
        themeLabel: "Theme", themeAuto: "Follow the system", themeLight: "Light", themeDark: "Dark",
        polynomial: "Polynomial",
        degree: "Degree",
        msgSize: "Message size",
        save: "Save",
        recap: "Summary",
        polyLabel: "Polynomial:",
        start: "Start",
        spectrum: "Distance spectrum",
        cancel: "Cancel",
        csv: "Export CSV",
        log: "log",
        linear: "linear",
        progressAria: "Enumeration progress",
        error: function (p) { return "error: " + p.msg; },
        enumerating: function (p) {
            return "enumerating 2^" + p.d + " " + (p.dual ? "dual codewords" : "codewords") +
                   " (estimated " + p.s + " s)\u2026";
        },
        cancelled: "cancelled",
        done: function (p) { return p.mode + ", done in " + p.s + " s"; },
        left: function (p) { return p.eta + " left"; },
        noPlotly: "Plotly did not load; the table and the CSV export still work.",
        axisW: "Hamming weight w",
        axisA: "number of codewords A(w)",
        dropped: function (p) {
            return p.n + " value" + (p.n > 1 ? "s" : "") +
                   " exceed double precision and are not drawn \u2014 use the log scale";
        }
    },
    fr: {
        title: "Spectre de distances des CRC",
        subtitle: "Distribution des poids du code form\u00e9 par un message et son CRC",
        langLabel: "Langue",
        themeLabel: "Th\u00e8me", themeAuto: "Suivre le syst\u00e8me", themeLight: "Clair", themeDark: "Sombre",
        polynomial: "Polyn\u00f4me",
        degree: "Degr\u00e9",
        msgSize: "Taille du message",
        save: "Valider",
        recap: "R\u00e9capitulatif",
        polyLabel: "Polyn\u00f4me :",
        start: "Lancer",
        spectrum: "Spectre de distances",
        cancel: "Annuler",
        csv: "Exporter en CSV",
        log: "log",
        linear: "lin\u00e9aire",
        progressAria: "Progression de l'\u00e9num\u00e9ration",
        error: function (p) { return "erreur : " + p.msg; },
        enumerating: function (p) {
            return "\u00e9num\u00e9ration de 2^" + p.d + " " + (p.dual ? "mots du code dual" : "mots de code") +
                   " (estimation : " + p.s + " s)\u2026";
        },
        cancelled: "annul\u00e9",
        done: function (p) { return p.mode + ", termin\u00e9 en " + p.s + " s"; },
        left: function (p) { return "reste " + p.eta; },
        noPlotly: "Plotly n'a pas pu \u00eatre charg\u00e9 ; le tableau et l'export CSV fonctionnent toujours.",
        axisW: "poids de Hamming w",
        axisA: "nombre de mots de code A(w)",
        dropped: function (p) {
            return p.n + " valeur" + (p.n > 1 ? "s d\u00e9passent" : " d\u00e9passe") +
                   " la pr\u00e9cision double et ne sont pas trac\u00e9es \u2014 utiliser l'\u00e9chelle log";
        }
    }
};

let LANG = "en";

/* translated text for key, with parameters for the message functions */
function tx(key, params) {
    const v = I18N[LANG][key] !== undefined ? I18N[LANG][key] : I18N.en[key];
    return typeof v === "function" ? v(params || {}) : v;
}

function store_get(key) {
    try { return localStorage.getItem(key); } catch (e) { return null; }   /* private mode / file:// */
}
function store_set(key, value) {
    try { localStorage.setItem(key, value); } catch (e) { /* ignore */ }
}

/* the status line is kept as [key, params] so it can be re-translated */
let statusMsg = null;
function set_status(key, params) {
    statusMsg = key ? [key, params] : null;
    render_status();
}
function render_status() {
    document.getElementById("spectrum_status").textContent =
        statusMsg ? tx(statusMsg[0], statusMsg[1]) : "";
}

function apply_static_text() {
    document.documentElement.lang = LANG;
    document.title = tx("title");
    document.querySelectorAll("[data-i18n]").forEach(function (el) { el.textContent = tx(el.dataset.i18n); });
    document.querySelectorAll("[data-i18n-value]").forEach(function (el) { el.value = tx(el.dataset.i18nValue); });
    document.querySelectorAll("[data-i18n-title]").forEach(function (el) { el.title = tx(el.dataset.i18nTitle); });
    document.querySelectorAll("[data-i18n-aria]").forEach(function (el) {
        el.setAttribute("aria-label", tx(el.dataset.i18nAria));
    });
    document.querySelectorAll("[data-lang]").forEach(function (el) {
        el.classList.toggle("active", el.dataset.lang === LANG);
        el.setAttribute("aria-pressed", String(el.dataset.lang === LANG));
    });
}

function set_lang(lang, save) {
    if (!I18N[lang]) return;
    LANG = lang;
    if (save !== false) store_set("site-lang", lang);
    apply_static_text();
    render_status();
    plot_spectrum();                      /* axis titles */
}

function set_theme(theme, save) {
    if (theme !== "light" && theme !== "dark") theme = "auto";
    const root = document.documentElement;
    if (theme === "auto") root.removeAttribute("data-theme");
    else root.setAttribute("data-theme", theme);
    document.querySelectorAll("[data-theme-choice]").forEach(function (el) {
        el.classList.toggle("active", el.dataset.themeChoice === theme);
        el.setAttribute("aria-pressed", String(el.dataset.themeChoice === theme));
    });
    if (save !== false) store_set("site-theme", theme);
    plot_spectrum();                      /* redraw in the new palette */
}

function init_lang_theme() {
    const saved = store_get("site-lang");
    set_lang(I18N[saved] ? saved
        : ((navigator.language || "").toLowerCase().indexOf("fr") === 0 ? "fr" : "en"), false);
    set_theme(store_get("site-theme"), false);

    document.querySelectorAll("[data-lang]").forEach(function (el) {
        el.addEventListener("click", function () { set_lang(el.dataset.lang); });
    });
    document.querySelectorAll("[data-theme-choice]").forEach(function (el) {
        el.addEventListener("click", function () { set_theme(el.dataset.themeChoice); });
    });

    /* another page of the site changed a setting in another tab: follow it */
    window.addEventListener("storage", function (ev) {
        if (ev.key === "site-theme") set_theme(ev.newValue, false);
        if (ev.key === "site-lang" && I18N[ev.newValue]) set_lang(ev.newValue, false);
    });

    /* in 'auto' the CSS follows the OS by itself; only the plot needs a redraw */
    if (window.matchMedia) {
        const mq = window.matchMedia("(prefers-color-scheme: dark)");
        const onChange = function () { plot_spectrum(); };
        if (mq.addEventListener) mq.addEventListener("change", onChange);
        else if (mq.addListener) mq.addListener(onChange);   /* older Safari */
    }
}

/* ---- progress bar --------------------------------------------------------
   Indeterminate until the first report lands: the worker pool takes a moment
   to spin up, and the in-thread path (2^d <= 2^20) never reports at all.
   ------------------------------------------------------------------------ */

let progressT0 = 0;
let progressLast = 0;

function progress_start() {
    const box   = document.getElementById("spectrum_progress");
    const fill  = document.getElementById("spectrum_progress_fill");
    const track = document.getElementById("spectrum_progress_track");
    progressT0 = performance.now();
    progressLast = 0;
    fill.style.width = "";
    document.getElementById("spectrum_progress_pct").textContent = "";
    track.removeAttribute("aria-valuenow");
    box.classList.add("indeterminate");
    box.hidden = false;
}

function progress_report(done, total) {
    const now = performance.now();
    const frac = total > 0 ? Math.min(1, done / total) : 0;
    if (frac < 1 && now - progressLast < 80) return;   /* ~12 fps is plenty */
    progressLast = now;

    const pct = 100 * frac;
    document.getElementById("spectrum_progress").classList.remove("indeterminate");
    document.getElementById("spectrum_progress_fill").style.width = pct.toFixed(2) + "%";
    document.getElementById("spectrum_progress_track")
            .setAttribute("aria-valuenow", pct.toFixed(0));

    let text = pct.toFixed(1) + "%";
    const elapsed = (now - progressT0) / 1000;
    if (frac > 0.01 && frac < 1 && elapsed > 1)
        text += "  \u00b7  " + tx("left", { eta: eta_text(elapsed * (1 - frac) / frac) });
    document.getElementById("spectrum_progress_pct").textContent = text;
}

function progress_stop() {
    const box = document.getElementById("spectrum_progress");
    box.hidden = true;
    box.classList.remove("indeterminate");
}

function eta_text(s) {
    if (s < 90)   return Math.max(1, Math.round(s)) + " s";
    if (s < 5400) return Math.round(s / 60) + " min";
    return (s / 3600).toFixed(1) + " h";
}

function run_spectrum() {
    const summary = document.getElementById("spectrum_summary");
    const tbody   = document.querySelector("#spectrum_table tbody");
    const csvBtn  = document.getElementById("button_csv");

    tbody.innerHTML = "";
    summary.textContent = "";
    csvBtn.disabled = true;
    spectrumResult = null;
    progress_stop();

    let m, K, polyLow;
    try {
        m = parseInt(document.getElementById("polynomial_input_degree").value, 10);
        K = parseInt(document.getElementById("message_size_input_field").value, 10);
        if (!(m >= 1) || !(K >= 1))
            throw new Error("CRC size and message size must be positive");
        if (m > CRC_MAX_DEGREE)
            throw new Error("CRC size " + m + " > " + CRC_MAX_DEGREE);
        if (Math.min(m, K) > CRC_MAX_ENUM_BITS)
            throw new Error("min(m,K) = " + Math.min(m, K) + " needs 2^" +
                            Math.min(m, K) + " codewords, out of reach");
        polyLow = polyLowFromInput(
            document.getElementById("polynomial_input_field").value, m);
    } catch (e) {
        set_status("error", { msg: e.message });
        return;
    }

    const plan = crcPlan(m, K);
    set_status("enumerating", { d: plan.d, dual: plan.dual, s: plan.seconds.toFixed(1) });

    spectrumControl = {};
    set_running(true);
    progress_start();
    const t0 = performance.now();

    crcSpectrumAsync(polyLow, m, K, progress_report, spectrumControl)
    .then(function (res) {
        set_running(false);
        progress_stop();
        spectrumResult = res;
        renderSpectrum(res, performance.now() - t0);
    }).catch(function (e) {
        set_running(false);
        progress_stop();
        if (e.message === "cancelled") set_status("cancelled");
        else set_status("error", { msg: e.message });
    });
}

function cancel_spectrum() {
    if (spectrumControl && spectrumControl.cancel) spectrumControl.cancel();
}

function bigToText(v) {
    const s = v.toString();
    if (s.length <= 15) return s;
    return s[0] + "." + s.slice(1, 7) + "e+" + (s.length - 1);
}

function renderSpectrum(res, dt) {
    const summary = document.getElementById("spectrum_summary");
    const tbody   = document.querySelector("#spectrum_table tbody");

    set_status("done", { mode: res.mode, s: (dt / 1000).toFixed(2) });
    summary.textContent =
        "[N=" + res.N + ", K=" + res.K + ", m=" + res.m + "]  " +
        "dmin = " + res.dmin + ",  A(dmin) = " + bigToText(res.Admin);

    const frag = document.createDocumentFragment();
    for (let w = 0; w <= res.N; w++) {
        if (res.A[w] === 0n) continue;
        const tr = document.createElement("tr");
        const tw = document.createElement("td");
        const ta = document.createElement("td");
        tw.textContent = w;
        ta.textContent = bigToText(res.A[w]);
        ta.title = res.A[w].toString();               /* full value on hover */
        tr.appendChild(tw);
        tr.appendChild(ta);
        frag.appendChild(tr);
    }
    tbody.appendChild(frag);
    document.getElementById("button_csv").disabled = false;
    plot_spectrum();
}

function export_spectrum_csv() {
    if (!spectrumResult) return;
    const res = spectrumResult;

    let csv = "# N=" + res.N + ", K=" + res.K + ", crcSize=" + res.m +
              ", dmin=" + res.dmin + ", " + res.mode + "\nw,A_w\n";
    for (let w = 0; w <= res.N; w++) csv += w + "," + res.A[w].toString() + "\n";

    const url = URL.createObjectURL(new Blob([csv], { type: "text/csv" }));
    const a = document.createElement("a");
    a.href = url;
    a.download = "crc_spectrum_N" + res.N + "_K" + res.K + "_m" + res.m + ".csv";
    a.click();
    URL.revokeObjectURL(url);
}
/* ==========================================================================
   Stem plot of the distance spectrum (MATLAB stem() style) via Plotly.

   A_w is a BigInt and routinely overflows a double (at K=1024 the peak is
   ~1e316), so the log scale is computed from the decimal string rather than
   by converting to Number, and is the default.
   ========================================================================== */

/* exact log10 of a BigInt, via its decimal digits -- never overflows */
function bigLog10(v) {
    const s = v.toString();
    const k = Math.min(17, s.length);
    return Math.log10(Number(s.slice(0, k))) + (s.length - k);
}

/* BigInt -> Number, saturating rather than returning Infinity silently */
function bigToFloat(v) {
    const s = v.toString();
    if (s.length <= 15) return Number(v);
    if (s.length > 308) return Infinity;
    return Number(s.slice(0, 17)) * Math.pow(10, s.length - 17);
}

/* The palette lives in crc.css as --plot-* tokens, so the plot follows the
   page theme without a second copy of the colours here. */
function plotColors() {
    const cs = getComputedStyle(document.documentElement);
    function get(name, fallback) {
        const v = cs.getPropertyValue(name).trim();
        return v || fallback;
    }
    return {
        stem:   get("--plot-stem",   "rgba(37, 99, 235, 0.45)"),
        marker: get("--plot-marker", "#2563eb"),
        dmin:   get("--plot-dmin",   "#dc2626"),
        grid:   get("--plot-grid",   "#e4e7ec"),
        axis:   get("--plot-axis",   "#98a2b3"),
        paper:  get("--plot-paper",  "#ffffff"),
        ink:    get("--plot-ink",    "#1d2939")
    };
}

function plot_spectrum() {
    const div = document.getElementById("spectrum_plot");
    if (!spectrumResult || !div) return;
    div.hidden = false;              /* must be laid out before Plotly sizes it */
    if (typeof Plotly === "undefined") {
        div.textContent = tx("noPlotly");
        return;
    }

    const res = spectrumResult;
    const C = plotColors();
    const logEl = document.getElementById("plot_scale_log");
    const useLog = logEl ? logEl.checked : true;

    const sx = [], sy = [];          /* stems, as null-separated segments */
    const mx = [], my = [], mt = []; /* the circle on top of each stem */
    let dropped = 0;                 /* points past double range, linear only */

    for (let w = 0; w <= res.N; w++) {
        const v = res.A[w];
        if (useLog && v === 0n) continue;      /* log10(0) has no place */
        const y = useLog ? bigLog10(v) : bigToFloat(v);
        if (!isFinite(y)) { dropped++; continue; }
        sx.push(w, w, null);
        sy.push(0, y, null);                   /* baseline: 0, i.e. A=1 in log */
        mx.push(w);
        my.push(y);
        mt.push("w = " + w + "<br>A(w) = " + bigToText(v));
    }

    const traces = [{
        x: sx, y: sy, type: "scatter", mode: "lines",
        line: { color: C.stem, width: 1.5 },
        hoverinfo: "skip", showlegend: false
    }, {
        x: mx, y: my, type: "scatter", mode: "markers",
        name: "A(w)",
        marker: { color: C.marker, size: 6 },
        text: mt, hovertemplate: "%{text}<extra></extra>"
    }];

    if (res.dmin > 0) {
        const yd = useLog ? bigLog10(res.A[res.dmin]) : bigToFloat(res.A[res.dmin]);
        traces.push({
            x: [res.dmin], y: [yd], type: "scatter", mode: "markers",
            name: "d<sub>min</sub> = " + res.dmin,
            marker: { color: C.dmin, size: 11, symbol: "circle-open",
                      line: { width: 2.5, color: C.dmin } },
            text: ["d_min = " + res.dmin + "<br>A = " + bigToText(res.Admin)],
            hovertemplate: "%{text}<extra></extra>"
        });
    }

    const yaxis = {
        title: { text: tx("axisA") },
        showgrid: true, gridcolor: C.grid,
        zeroline: true, zerolinecolor: C.axis,
        linecolor: C.axis, mirror: true, ticks: "outside"
    };

    if (useLog) {
        let top = 1;
        for (const y of my) if (y > top) top = y;
        top = Math.ceil(top);
        const step = top <= 12 ? 1 : (top <= 40 ? 5 : 10);
        const tv = [], tt = [];
        for (let k = 0; k <= top; k += step) {
            tv.push(k);
            tt.push("10<sup>" + k + "</sup>");
        }
        yaxis.tickvals = tv;
        yaxis.ticktext = tt;
        yaxis.range = [-0.05 * top, 1.05 * top];
    } else {
        yaxis.rangemode = "tozero";
        yaxis.tickformat = "~e";
    }

    const layout = {
        margin: { l: 75, r: 75, t: 30, b: 55 },
        paper_bgcolor: C.paper,
        plot_bgcolor: C.paper,
        font: { family: "system-ui, -apple-system, sans-serif", size: 13, color: C.ink },
        hovermode: "closest",
        hoverlabel: { bgcolor: C.paper, bordercolor: C.axis, font: { color: C.ink } },
        modebar: { color: C.axis, activecolor: C.marker, bgcolor: "rgba(0,0,0,0)" },
        legend: { orientation: "h", x: 0.5, xanchor: "center", y: 1.1 },
        xaxis: {
            title: { text: tx("axisW") },
            showgrid: true, gridcolor: C.grid,
            zeroline: false,
            linecolor: C.axis, mirror: true, ticks: "outside",
            range: [-0.5, res.N + 0.5]
        },
        yaxis: yaxis
    };

    if (dropped > 0) {
        layout.annotations = [{
            text: tx("dropped", { n: dropped }),
            showarrow: false, xref: "paper", yref: "paper",
            x: 0.5, y: 1.05, font: { color: C.dmin, size: 12 }
        }];
    }

    Plotly.react(div, traces, layout, {
        responsive: true,
        displaylogo: false,
        toImageButtonOptions: {
            filename: "crc_spectrum_N" + res.N + "_K" + res.K + "_m" + res.m,
            format: "png", scale: 2
        }
    });
}

/* ---- boot ---------------------------------------------------------------- */

init_lang_theme();
