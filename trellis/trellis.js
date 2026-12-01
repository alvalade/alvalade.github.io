/*
 * Trellis explorer: rate 1/n convolutional codes with one binary input.
 * Feedforward or recursive systematic encoders, tailbiting or zero-tail.
 *
 * Conventions (same as MATLAB's poly2trellis):
 *  - Each octal generator is read as a binary number, right-aligned on K bits,
 *    where K = constraint length = longest generator in bits.
 *    The leftmost (MSB) bit taps the current register input, the rightmost
 *    the oldest register bit.
 *  - The state holds the m = K-1 previous register bits, most recent as MSB.
 *    Feedforward: the register bit is the input u.
 *    Recursive:   the register bit is a = u + (feedback taps of g0 on the state),
 *                 g0 being the FIRST generator (as in poly2trellis(K, G, G(1))).
 *                 Output j is then g_j/g0, so output 0 is u itself (systematic).
 *  - The output bits of a transition are listed in generator order.
 *
 * The encoder is linear: next(s, u) = A s + B u over GF(2), with A s = next(s, 0).
 *  - Tailbiting: the start state s0 must satisfy s0 = A^N s0 + z(u), where z(u)
 *    is the final state when starting from 0. This has a unique solution iff
 *    I + A^N is invertible. Always true for feedforward codes (A is nilpotent),
 *    but not for recursive ones: some lengths N are forbidden.
 *  - Zero-tail: start in 0; after the N information bits, m tail inputs are
 *    chosen so that the register input is 0, which flushes the state to 0.
 */
(() => {
    'use strict';

    // ===== Constants =====
    const DX = 90;            // world distance between two time columns
    const DY = 46;            // world distance between two state rows
    const NODE_R = 7;         // world radius of a node
    const TOP = 26;           // px height of the time-index strip
    const MAX_ZOOM = 8;
    const MAX_K = 10;         // max constraint length (512 states)
    const MAX_N = 4096;       // max number of information bits
    const WHEEL_SPEED = 0.0015;
    const INF = 0x3fffffff;
    const BAD_N_SHOWN = 6;    // how many forbidden RSTB lengths to list

    // ===== Translations =====
    const I18N = {
        en: {
            title: 'Trellis explorer',
            subtitle: 'Convolutional codes with one binary input · tailbiting or zero-tail · feedforward or recursive · generators in octal',
            langLabel: 'Language',
            themeLabel: 'Theme',
            themeAuto: 'Follow the system',
            themeLight: 'Light',
            themeDark: 'Dark',
            gens: 'Generators (octal)',
            gensPh: 'e.g. 5 7  or  133 171',
            ntransTB: 'Transitions',
            ntransZT: 'Info bits (+ m tail)',
            encLabel: 'Encoder',
            encFF: 'Feedforward',
            encRSC: 'Recursive (RSC)',
            termLabel: 'Termination',
            termTB: 'Tailbiting (TB)',
            termZT: 'Zero-tail (ZT)',
            msg: 'Message (0s and 1s)',
            msgPh: 'e.g. 1 0 1 1 0 0 1 0',
            draw: 'Draw',
            random: 'Random message',
            zoomBoth: 'Zoom',
            zoomTime: 'Time ↔',
            zoomStates: 'States ↕',
            zoomIn: 'Zoom in',
            zoomOut: 'Zoom out',
            fit: 'Fit',
            fitTitle: 'Fit the whole trellis',
            input0: 'input 0',
            input1: 'input 1',
            prevPath: 'Previous path',
            hintNav: 'Scroll or pinch: zoom · Shift+scroll, or scroll over the time axis: horizontal zoom · Alt+scroll, or scroll over the state axis: vertical zoom · drag: pan',
            hintClick: 'Click a node on the path to flip its input bit, or any other node to route the path through it',
            output: 'Output',
            inputMsg: 'Input message',
            encodedMsg: 'Encoded message',
            copy: 'Copy',
            copied: 'Copied',
            copyFailed: 'Copy failed',
            steps: 'Step-by-step table',
            thState: 'state',
            thInput: 'input',
            thOutput: 'output',
            thNext: 'next state',
            sumCode: 'Code',
            sumCodeTB: ({ n, K, m, S }) => `rate 1/${n}, constraint length K = ${K} (memory ${m}), ${S} states`,
            sumCodeZT: ({ N, M, r, K, m, S }) => `rate ${N}/${M} ≈ ${r}, constraint length K = ${K} (memory ${m}), ${S} states`,
            sumEnc: 'Encoder',
            sumEncFF: 'feedforward (non-recursive)',
            sumEncRSC: 'recursive systematic: the first generator g₀ is the feedback polynomial; outputs u, g₁/g₀, g₂/g₀, …',
            sumGens: 'Generators',
            sumGensNote: '(leftmost bit = current register input)',
            sumFeedback: 'feedback',
            sumTerm: 'Termination',
            sumTermTB: 'tailbiting — start state = end state =',
            sumTermZT: ({ m }) => `zero-tail — ${m} tail transition${m > 1 ? 's' : ''} bring${m > 1 ? '' : 's'} the encoder back to state`,
            sumStateNote: '(state bits: most recent register bit first)',
            sumRSTB: 'RSTB undefined for N =',
            sumRSTBNone: ({ max }) => `none up to ${max}`,
            sumLen: 'Lengths',
            sumLenTB: ({ N, M }) => `${N} input bits → ${M} coded bits`,
            sumLenZT: ({ N, m, M }) => `${N} info bits + ${m} tail transitions → ${M} coded bits`,
            sumWeight: 'Codeword weight',
            ttSame: '(same as t = 0)',
            ttState: 'state',
            ttTail: 'tail transition: the input is forced to flush the register',
            ttEnd: 'end of the zero-tail trellis',
            ttFlip: ({ i, a, b }) => `Click to flip u[${i}] (${a} → ${b})`,
            ttRoute: ({ m }) => `Click to route the path through this node (changes as few as possible of the ${m} input bit${m > 1 ? 's' : ''} before it)`,
            errGenEmpty: 'Enter at least one octal generator, e.g. "5 7".',
            errGenOctal: ({ tok }) => `Generator "${tok}" is not an octal number.`,
            errGenZero: 'A generator cannot be 0.',
            errKSmall: 'The constraint length must be at least 2 (the encoder needs memory).',
            errKLarge: ({ K, max, S }) => `Constraint length ${K} is too large (max ${max}, i.e. ${S} states).`,
            errRecGens: 'Recursive mode needs a feedback polynomial followed by at least one parity generator, e.g. "7 5".',
            errFeedback: 'In recursive mode the first generator is the feedback polynomial: it must be the longest one (its leftmost bit taps the current register input).',
            errRSTB: ({ N, list }) => `Recursive tailbiting is undefined for N = ${N}: the circulation state is not unique (I + A^N is singular). Lengths to avoid: ${list}${list.endsWith('…') ? '' : '.'}`,
            errN: ({ max }) => `The number of transitions must be an integer between 1 and ${max}.`,
            errMsg: 'The message may only contain 0s and 1s (spaces and commas are ignored).',
            notePad: ({ len, pad, N }) => `The message has ${len} bit${len === 1 ? '' : 's'}: padded with ${pad} zero${pad === 1 ? '' : 's'} to ${N} bits.`,
            noteTrunc: ({ len, N }) => `The message has ${len} bits: only the first ${N} are used.`,
            noteWrap: ({ m }) => `Fewer transitions than the encoder memory (${m}): the tailbiting state wraps around the message.`,
            errInternal: 'Internal error: the path does not close properly.',
            flipped: ({ i, b }) => `Input bit u[${i}] flipped to ${b}.`,
            tailForced: 'Tail inputs are forced by the termination and cannot be flipped.',
            unreachable: ({ state, t }) => `State ${state} cannot be reached at t = ${t}.`,
            routed: ({ state, t, list }) => `Path routed through state ${state} at t = ${t} (changed ${list}).`,
            exportFigure: 'Export figure',
            exportFormat: 'Export format',
            exportTitle: 'Export',
            close: 'Close',
            exportVisible: 'Visible region',
            exportAll: 'Whole trellis',
            exportBranches: 'All branches',
            exportLabels: 'Labels on the path',
            tikzStandalone: 'Standalone document',
            download: ({ ext }) => `Download .${ext}`,
            exportInfo: ({ cols, rows, lines, kb }) => `${cols} transition${cols === 1 ? '' : 's'} × ${rows} states · ${lines} lines, ${kb} kB`,
            tikzNote: 'needs \\usepackage{tikz}',
            tikzNoteStandalone: 'compiles on its own (pdflatex)',
            svgNote: 'vector image for browsers, Inkscape, slides…',            dminTitle: 'Minimum distance',
            dminCompute: 'Compute',
            dminComputing: ({ pct }) => `Searching all paths… ${pct}%`,
            dminLarge: 'Large code: click "Compute" to run the exact search (it may take a few seconds).',            dminRtz: 'Lowest-weight RTZ path',
            dminRtzVal: ({ w, L }) => `weight ${w} (leaves state 0 and returns after ${L} transitions)`,
            dminNoneRtz: ({ L }) => `none (a detour needs at least ${L} transitions)`,
            dminCycle: 'Lowest-weight TB cycle avoiding state 0',
            dminCycleVal: ({ w }) => `weight ${w}`,
            dminNone: 'none',
            dminShow: 'Show on trellis',
            dminShown: ({ w }) => `Showing a minimum-weight path (codeword weight ${w}).`,
            dminNoteTB: 'Exact search over all tailbiting paths of length N, up to rotation. It depends only on the encoder and N, not on the message.',
            dminNoteZT: 'Zero-tail: every nonzero codeword contains a detour from state 0 back to 0, so d_min is the weight of the lightest detour fitting in N + m transitions. It depends only on the encoder and N, not on the message.',
        },
        fr: {
            title: 'Explorateur de treillis',
            subtitle: 'Codes convolutifs à une entrée binaire · circulaires ou fermés à zéro · non récursifs ou récursifs · générateurs en octal',
            langLabel: 'Langue',
            themeLabel: 'Thème',
            themeAuto: 'Suivre le système',
            themeLight: 'Clair',
            themeDark: 'Sombre',
            gens: 'Générateurs (octal)',
            gensPh: 'ex. 5 7  ou  133 171',
            ntransTB: 'Transitions',
            ntransZT: 'Bits d\'info (+ m de fermeture)',
            encLabel: 'Codeur',
            encFF: 'Non récursif',
            encRSC: 'Récursif (RSC)',
            termLabel: 'Terminaison',
            termTB: 'Circulaire (TB)',
            termZT: 'Fermeture à zéro (ZT)',
            msg: 'Message (0 et 1)',
            msgPh: 'ex. 1 0 1 1 0 0 1 0',
            draw: 'Tracer',
            random: 'Message aléatoire',
            zoomBoth: 'Zoom',
            zoomTime: 'Temps ↔',
            zoomStates: 'États ↕',
            zoomIn: 'Agrandir',
            zoomOut: 'Réduire',
            fit: 'Ajuster',
            fitTitle: 'Afficher tout le treillis',
            input0: 'entrée 0',
            input1: 'entrée 1',
            prevPath: 'Chemin précédent',
            hintNav: 'Molette ou pincement : zoom · Maj+molette, ou molette sur l\'axe du temps : zoom horizontal · Alt+molette, ou molette sur l\'axe des états : zoom vertical · glisser : déplacer',
            hintClick: 'Cliquer sur un nœud du chemin inverse son bit d\'entrée ; cliquer sur un autre nœud fait passer le chemin par ce nœud',
            output: 'Sortie',
            inputMsg: 'Message d\'entrée',
            encodedMsg: 'Message codé',
            copy: 'Copier',
            copied: 'Copié',
            copyFailed: 'Échec de la copie',
            steps: 'Tableau pas à pas',
            thState: 'état',
            thInput: 'entrée',
            thOutput: 'sortie',
            thNext: 'état suivant',
            sumCode: 'Code',
            sumCodeTB: ({ n, K, m, S }) => `rendement 1/${n}, longueur de contrainte K = ${K} (mémoire ${m}), ${S} états`,
            sumCodeZT: ({ N, M, r, K, m, S }) => `rendement ${N}/${M} ≈ ${r}, longueur de contrainte K = ${K} (mémoire ${m}), ${S} états`,
            sumEnc: 'Codeur',
            sumEncFF: 'non récursif',
            sumEncRSC: 'récursif systématique : le premier générateur g₀ est le polynôme de rétroaction ; sorties u, g₁/g₀, g₂/g₀, …',
            sumGens: 'Générateurs',
            sumGensNote: '(bit de gauche = entrée courante du registre)',
            sumFeedback: 'rétroaction',
            sumTerm: 'Terminaison',
            sumTermTB: 'circulaire (tail-biting) — état initial = état final =',
            sumTermZT: ({ m }) => `fermeture à zéro — ${m} transition${m > 1 ? 's' : ''} de fermeture ramène${m > 1 ? 'nt' : ''} le codeur à l'état`,
            sumStateNote: '(bits d\'état : le plus récent en premier)',
            sumRSTB: 'RSTB indéfini pour N =',
            sumRSTBNone: ({ max }) => `aucun jusqu'à ${max}`,
            sumLen: 'Longueurs',
            sumLenTB: ({ N, M }) => `${N} bits d'entrée → ${M} bits codés`,
            sumLenZT: ({ N, m, M }) => `${N} bits d'information + ${m} transitions de fermeture → ${M} bits codés`,
            sumWeight: 'Poids du mot de code',
            ttSame: '(identique à t = 0)',
            ttState: 'état',
            ttTail: 'transition de fermeture : l\'entrée est imposée pour vider le registre',
            ttEnd: 'fin du treillis fermé à zéro',
            ttFlip: ({ i, a, b }) => `Cliquer pour inverser u[${i}] (${a} → ${b})`,
            ttRoute: ({ m }) => `Cliquer pour faire passer le chemin par ce nœud (modifie le moins possible ${m > 1 ? `des ${m} bits d'entrée précédents` : 'le bit d\'entrée précédent'})`,
            errGenEmpty: 'Saisir au moins un générateur en octal, par ex. « 5 7 ».',
            errGenOctal: ({ tok }) => `Le générateur « ${tok} » n'est pas un nombre octal.`,
            errGenZero: 'Un générateur ne peut pas valoir 0.',
            errKSmall: 'La longueur de contrainte doit valoir au moins 2 (le codeur a besoin de mémoire).',
            errKLarge: ({ K, max, S }) => `Longueur de contrainte ${K} trop grande (max ${max}, soit ${S} états).`,
            errRecGens: 'Le mode récursif nécessite un polynôme de rétroaction suivi d\'au moins un générateur de parité, par ex. « 7 5 ».',
            errFeedback: 'En mode récursif, le premier générateur est le polynôme de rétroaction : il doit être le plus long (son bit de gauche agit sur l\'entrée courante du registre).',
            errRSTB: ({ N, list }) => `Le codage circulaire récursif n'est pas défini pour N = ${N} : l'état de circulation n'est pas unique (I + A^N est singulière). Longueurs à éviter : ${list}${list.endsWith('…') ? '' : '.'}`,
            errN: ({ max }) => `Le nombre de transitions doit être un entier entre 1 et ${max}.`,
            errMsg: 'Le message ne peut contenir que des 0 et des 1 (espaces et virgules ignorés).',
            notePad: ({ len, pad, N }) => `Le message compte ${len} bit${len > 1 ? 's' : ''} : complété par ${pad} zéro${pad > 1 ? 's' : ''} jusqu'à ${N} bits.`,
            noteTrunc: ({ len, N }) => `Le message compte ${len} bits : seuls les ${N} premiers sont utilisés.`,
            noteWrap: ({ m }) => `Moins de transitions que la mémoire du codeur (${m}) : l'état circulaire reboucle sur le message.`,
            errInternal: 'Erreur interne : le chemin ne se referme pas correctement.',
            flipped: ({ i, b }) => `Bit d'entrée u[${i}] passé à ${b}.`,
            tailForced: 'Les entrées de fermeture sont imposées et ne peuvent pas être inversées.',
            unreachable: ({ state, t }) => `L'état ${state} est inaccessible en t = ${t}.`,
            routed: ({ state, t, list }) => `Chemin dévié par l'état ${state} en t = ${t} (modifié : ${list}).`,
            exportFigure: 'Exporter la figure',
            exportFormat: "Format d'export",
            exportTitle: 'Exporter',
            close: 'Fermer',
            exportVisible: 'Zone visible',
            exportAll: 'Treillis complet',
            exportBranches: 'Toutes les branches',
            exportLabels: 'Étiquettes sur le chemin',
            tikzStandalone: 'Document autonome (standalone)',
            download: ({ ext }) => `Télécharger .${ext}`,
            exportInfo: ({ cols, rows, lines, kb }) => `${cols} transition${cols > 1 ? 's' : ''} × ${rows} états · ${lines} lignes, ${kb} ko`,
            tikzNote: 'nécessite \\usepackage{tikz}',
            tikzNoteStandalone: 'compilable tel quel (pdflatex)',
            svgNote: 'image vectorielle pour navigateurs, Inkscape, diapos…',            dminTitle: 'Distance minimale',
            dminCompute: 'Calculer',
            dminComputing: ({ pct }) => `Recherche sur tous les chemins… ${pct} %`,
            dminLarge: 'Code de grande taille : cliquer sur « Calculer » pour lancer la recherche exacte (quelques secondes possibles).',            dminRtz: 'Chemin RTZ de poids minimal',
            dminRtzVal: ({ w, L }) => `poids ${w} (quitte l'état 0 et y revient après ${L} transitions)`,
            dminNoneRtz: ({ L }) => `aucun (un détour demande au moins ${L} transitions)`,
            dminCycle: 'Cycle TB de poids minimal évitant l\'état 0',
            dminCycleVal: ({ w }) => `poids ${w}`,
            dminNone: 'aucun',
            dminShow: 'Afficher sur le treillis',
            dminShown: ({ w }) => `Affichage d'un chemin de poids minimal (poids du mot de code : ${w}).`,
            dminNoteTB: 'Recherche exacte sur tous les chemins circulaires de longueur N, à rotation près. Elle ne dépend que du codeur et de N, pas du message.',
            dminNoteZT: 'Fermeture à zéro : tout mot de code non nul contient un détour de l\'état 0 vers l\'état 0, donc d_min est le poids du détour le plus léger tenant dans N + m transitions. Elle ne dépend que du codeur et de N, pas du message.',
        },
    };

    let lang = 'en';
    function tr(key, params = {}) {
        const v = I18N[lang][key] ?? I18N.en[key] ?? key;
        return typeof v === 'function' ? v(params) : v;
    }

    class UserError extends Error {
        constructor(key, params = {}) { super(key); this.key = key; this.params = params; }
    }

    // ===== DOM =====
    const $ = id => document.getElementById(id);
    const form = $('config');
    const gensIn = $('gens');
    const nIn = $('ntrans');
    const nLabel = $('ntrans-label');
    const msgIn = $('msg');
    const statusEl = $('status');
    const wrap = $('canvas-wrap');
    const canvas = $('trellis');
    const tooltip = $('tooltip');
    const copyBtn = $('copy');
    const showPrevEl = $('show-prev');
    let showPrev = true;    // display the previous path as a ghost
    const ctx = canvas.getContext('2d');

    // ===== Small helpers =====
    const clamp = (x, a, b) => Math.min(b, Math.max(a, x));
    const mod = (a, n) => ((a % n) + n) % n;
    const bin = (x, w) => x.toString(2).padStart(w, '0');
    const radioValue = name => document.querySelector(`input[name="${name}"]:checked`).value;

    function parity(x) {
        x ^= x >>> 16; x ^= x >>> 8; x ^= x >>> 4; x ^= x >>> 2; x ^= x >>> 1;
        return x & 1;
    }

    function popcount(x) {
        let c = 0;
        for (; x; x &= x - 1) c++;
        return c;
    }

    function niceStride(minStep) {
        if (minStep <= 1) return 1;
        for (let e = 1; ; e *= 10) {
            for (const f of [1, 2, 5]) if (f * e >= minStep) return f * e;
        }
    }

    // ===== Code construction =====
    function parseGenSpec(text, rec) {
        const tokens = text.trim().split(/[\s,;()[\]]+/).filter(Boolean);
        if (!tokens.length) throw new UserError('errGenEmpty');
        const gens = tokens.map(tok => {
            if (!/^[0-7]+$/.test(tok)) throw new UserError('errGenOctal', { tok });
            const g = parseInt(tok, 8);
            if (g === 0) throw new UserError('errGenZero');
            return g;
        });
        const K = Math.max(...gens.map(g => g.toString(2).length));
        if (K < 2) throw new UserError('errKSmall');
        if (K > MAX_K) throw new UserError('errKLarge', { K, max: MAX_K, S: 1 << (MAX_K - 1) });
        if (rec) {
            if (gens.length < 2) throw new UserError('errRecGens');
            if (gens[0].toString(2).length !== K) throw new UserError('errFeedback');
        }
        return {
            tokens: tokens.map(t => t.replace(/^0+(?=.)/, '')),
            gens, K, rec,
            key: `${rec ? 'rsc' : 'ff'}:${gens.join(',')}`,
        };
    }

    function buildCode({ tokens, gens, K, rec, key }) {
        const m = K - 1, S = 1 << m, n = gens.length;
        const next = new Int32Array(2 * S);
        const out = new Int32Array(2 * S);
        for (let s = 0; s < S; s++) {
            for (let u = 0; u < 2; u++) {
                // register input: u itself, or u + feedback (taps of g0 on the state)
                const a = rec ? u ^ parity(s & gens[0]) : u;
                const reg = (a << m) | s;          // [a, s_1, ..., s_m], a is the MSB
                let o = 0;
                for (const g of gens) o = (o << 1) | parity(reg & g);
                next[2 * s + u] = reg >> 1;        // shift: a becomes the state MSB
                out[2 * s + u] = o;
            }
        }
        const code = { tokens, gens, K, m, S, n, rec, next, out, key };
        code.badN = rec ? rstbBadLengths(code) : [];
        return code;
    }

    // Map s -> s + A^N s. Tailbiting is well defined iff it is a bijection;
    // its inverse gives the circulation state from the zero-state response.
    // A (zero-input transition) is linear, so A^N s is the XOR of A^N e_i over
    // the bits i of s: only m walks of length N are needed, then O(S).
    function tbInverse(code, N) {
        const { S, m, next } = code;
        const col = new Int32Array(m);
        for (let i = 0; i < m; i++) {
            let p = 1 << i;
            for (let t = 0; t < N && p; t++) p = next[2 * p];
            col[i] = p;
        }
        const img = new Int32Array(S);          // A^N s
        const inv = new Int32Array(S).fill(-1);
        inv[0] = 0;
        for (let s = 1; s < S; s++) {
            const low = s & -s;
            img[s] = img[s ^ low] ^ col[31 - Math.clz32(low)];
            const f = s ^ img[s];
            if (inv[f] >= 0) return null;
            inv[f] = s;
        }
        return inv;
    }

    // First few lengths N for which I + A^N is singular (recursive codes only).
    // That happens iff A^N d = d for some nonzero d, i.e. iff a nonzero state
    // lies on a zero-input cycle whose length divides N. So: find the cycle
    // lengths of s -> A s once (O(S)), then test divisibility.
    function rstbBadLengths(code) {
        const { S, next } = code;
        const mark = new Uint8Array(S);         // 0 unseen, 1 on current walk, 2 done
        const pos = new Int32Array(S);
        const lengths = new Set();
        for (let start = 1; start < S; start++) {
            if (mark[start]) continue;
            let s = start, k = 0;
            while (mark[s] === 0) { mark[s] = 1; pos[s] = k++; s = next[2 * s]; }
            if (mark[s] === 1 && s !== 0) lengths.add(k - pos[s]);
            for (let p = start; mark[p] === 1; p = next[2 * p]) mark[p] = 2;
        }
        const bad = [];
        for (let N = 1; N <= MAX_N && bad.length < BAD_N_SHOWN; N++) {
            for (const L of lengths) if (N % L === 0) { bad.push(N); break; }
        }
        return bad;
    }

    const fmtBad = code => (code.badN.length
        ? code.badN.join(', ') + (code.badN.length >= BAD_N_SHOWN ? ', …' : '')
        : tr('sumRSTBNone', { max: MAX_N }));

    // ===== Encoding =====
    // Returns { T, uAll, states, outs, ok } where T is the number of trellis
    // transitions (N for tailbiting, N + m for zero-tail) and uAll the inputs
    // including the forced tail inputs.
    function encode(code, u, term, tbInv) {
        const { m, next, out } = code;
        const N = u.length;
        if (term === 'tb') {
            let z = 0;
            for (let t = 0; t < N; t++) z = next[2 * z + u[t]];
            let s = tbInv[z];
            const states = new Int32Array(N + 1);
            const outs = new Int32Array(N);
            states[0] = s;
            for (let t = 0; t < N; t++) {
                const i = 2 * s + u[t];
                outs[t] = out[i];
                s = next[i];
                states[t + 1] = s;
            }
            return { T: N, uAll: u.slice(), states, outs, ok: states[N] === states[0] };
        }
        const T = N + m;
        const uAll = new Uint8Array(T);
        const states = new Int32Array(T + 1);
        const outs = new Int32Array(T);
        let s = 0;
        for (let t = 0; t < T; t++) {
            // tail: pick the input whose register input is 0 (flushes the state)
            const b = t < N ? u[t] : (next[2 * s] >> (m - 1)) & 1;
            const i = 2 * s + b;
            uAll[t] = b;
            outs[t] = out[i];
            s = next[i];
            states[t + 1] = s;
        }
        return { T, uAll, states, outs, ok: s === 0 };
    }

    function parseMessage(text) {
        const clean = text.replace(/[\s,;]+/g, '');
        if (/[^01]/.test(clean)) throw new UserError('errMsg');
        return Array.from(clean, c => (c === '1' ? 1 : 0));
    }

    // ===== Application state =====
    const app = {
        code: null,     // built code
        N: 0,           // number of information bits
        T: 0,           // number of trellis transitions
        term: 'tb',     // 'tb' | 'zt'
        tbInv: null,    // circulation-state table (tailbiting)
        u: null,        // Uint8Array, information bits
        enc: null,      // { T, uAll, states, outs, ok }
        prev: null,     // previous path { states, uAll }, drawn as a ghost
        hover: null,    // hovered node {t, s}
        hlT: -1,        // highlighted transition index
        hlBand: false,  // draw a band on the canvas for hlT
    };

    // Separate horizontal (kx) and vertical (ky) scales.
    const view = {
        kx: 1, ky: 1, ox: 0, oy: 0, W: 0, H: 0, dpr: 1,
        minKx: 0.01, minKy: 0.01, needsFit: true,
    };
    let gutter = 48;
    let C = {};         // theme colours, read from CSS variables

    // Is node (t, s) part of the trellis? In zero-tail mode the first m columns
    // only reach states whose oldest bits are 0, and the tail columns only
    // states whose newest bits are 0.
    function validFn() {
        if (app.term === 'tb') return () => true;
        const m = app.code.m, N = app.N;
        return (t, s) => (t >= m || (s & ((1 << (m - t)) - 1)) === 0)
            && (t <= N || (s >> (m - (t - N))) === 0);
    }

    // ===== Status line (kept as keys so it can be re-translated) =====
    let lastStatus = { items: [], isError: false };

    function setStatus(items, isError = false) {
        lastStatus = { items, isError };
        renderStatus();
    }

    function renderStatus() {
        statusEl.textContent = lastStatus.items.map(([k, p]) => tr(k, p)).join(' ');
        statusEl.classList.toggle('error', lastStatus.isError);
    }

    function fail(err, input) {
        if (!(err instanceof UserError)) throw err;
        input.classList.add('invalid');
        setStatus([[err.key, err.params]], true);
        return false;
    }

    function updateNLabel() {
        nLabel.textContent = tr(radioValue('term') === 'zt' ? 'ntransZT' : 'ntransTB');
    }

    // ===== Reading the form =====
    function applyInputs({ refit = false } = {}) {
        for (const el of [gensIn, nIn, msgIn]) el.classList.remove('invalid');
        const term = radioValue('term');
        const rec = radioValue('enc') === 'rsc';
        updateNLabel();

        let spec, bits;
        try { spec = parseGenSpec(gensIn.value, rec); } catch (e) { return fail(e, gensIn); }
        const code = app.code && app.code.key === spec.key ? app.code : buildCode(spec);

        const N = Number(nIn.value);
        if (!Number.isInteger(N) || N < 1 || N > MAX_N) {
            return fail(new UserError('errN', { max: MAX_N }), nIn);
        }

        let tbInv = null;
        if (term === 'tb') {
            const same = app.code === code && app.N === N && app.term === 'tb' && app.tbInv;
            tbInv = same ? app.tbInv : tbInverse(code, N);
            if (!tbInv) return fail(new UserError('errRSTB', { N, list: fmtBad(code) }), nIn);
        }

        try { bits = parseMessage(msgIn.value); } catch (e) { return fail(e, msgIn); }

        const notes = [];
        if (bits.length < N) notes.push(['notePad', { len: bits.length, pad: N - bits.length, N }]);
        else if (bits.length > N) notes.push(['noteTrunc', { len: bits.length, N }]);
        if (term === 'tb' && N < code.m) notes.push(['noteWrap', { m: code.m }]);

        const u = new Uint8Array(N);
        for (let i = 0; i < Math.min(N, bits.length); i++) u[i] = bits[i];

        const structural = app.code !== code || app.N !== N || app.term !== term;
        app.code = code;
        app.N = N;
        app.term = term;
        app.T = term === 'zt' ? N + code.m : N;
        app.tbInv = tbInv;
        app.u = u;
        app.hover = null;
        app.hlT = -1;
        if (structural) { app.enc = null; app.prev = null; }
        recompute();

        if (structural) computeGutter();
        if (refit || structural) fitView();
        if (structural) scheduleDmin(false);

        if (!app.enc.ok) notes.push(['errInternal', {}]);
        setStatus(notes, !app.enc.ok);
        refresh();
        return true;
    }

    // Re-encode; when the path actually changes, the old one becomes the ghost.
    function recompute() {
        const old = app.enc;
        app.enc = encode(app.code, app.u, app.term, app.tbInv);
        if (old && old.T === app.enc.T && pathDiffers(old, app.enc)) {
            app.prev = { states: old.states, uAll: old.uAll };
        }
    }

    function pathDiffers(a, b) {
        for (let t = 0; t < a.T; t++) {
            if (a.states[t] !== b.states[t] || a.uAll[t] !== b.uAll[t]) return true;
        }
        return false;
    }

    // Transition t of the previous path is not a transition of the current one.
    const ghostAt = (prev, enc, t) => prev.states[t] !== enc.states[t] || prev.uAll[t] !== enc.uAll[t];

    function refresh() {
        writeHash();
        renderOutput();
        draw();
    }

    // ===== Clicking a node =====
    function clickNode(t, s) {
        const { code, N, term, u, enc } = app;
        if (enc.states[t] === s) {
            if (term === 'zt' && t >= N) {
                setStatus([['tailForced', {}]]);
                return;
            }
            const tc = t === N ? 0 : t;   // tailbiting: last column is the first column
            u[tc] ^= 1;
            recompute();
            setStatus([['flipped', { i: tc, b: u[tc] }]]);
        } else if (!routeThrough(t, s)) {
            setStatus([['unreachable', { state: bin(s, code.m), t }]], true);
            return;
        }
        msgIn.value = app.u.join('');
        msgIn.classList.remove('invalid');
        refresh();
    }

    // Make the path go through (t, s) by changing as few as possible of the
    // m information bits just before t (wrapping around in tailbiting mode).
    // The encoder is linear in every mode (including recursive tailbiting,
    // where the start state depends on the whole message), so the state at t
    // is c + sum_j w_j v_j over the chosen bits w: m + 1 encodings give c and
    // the v_j, then all 2^m choices are scanned with one XOR each.
    function routeThrough(t, s) {
        const { code, N, term, u } = app;
        const tc = term === 'tb' && t === N ? 0 : t;
        const pos = [];
        for (let k = code.m; k >= 1; k--) {
            let i = tc - k;
            if (term === 'tb') i = mod(i, N);
            else if (i < 0 || i >= N) continue;
            if (!pos.includes(i)) pos.push(i);
        }
        const stateAt = bits => encode(code, bits, term, app.tbInv).states[t];
        const base = u.slice();
        for (const i of pos) base[i] = 0;
        const c = stateAt(base);
        const v = pos.map(i => {
            base[i] = 1;
            const d = stateAt(base) ^ c;
            base[i] = 0;
            return d;
        });
        let w0 = 0;                             // current values of the chosen bits
        pos.forEach((i, j) => { if (u[i]) w0 |= 1 << j; });

        const count = 1 << pos.length;
        const val = new Int32Array(count);
        val[0] = c;
        let bestW = -1, bestD = INF;
        for (let w = 0; w < count; w++) {
            if (w) {
                const low = w & -w;
                val[w] = val[w ^ low] ^ v[31 - Math.clz32(low)];
            }
            if (val[w] !== s) continue;
            const d = popcount(w ^ w0);
            if (d < bestD) { bestD = d; bestW = w; }
        }
        if (bestW < 0) return false;
        const best = u.slice();
        pos.forEach((i, j) => { best[i] = (bestW >> j) & 1; });
        const list = pos.filter(i => best[i] !== u[i])
            .sort((a, b) => a - b)
            .map(i => `u[${i}] ${u[i]}→${best[i]}`)
            .join(', ');
        u.set(best);
        recompute();
        setStatus([['routed', { state: bin(s, code.m), t, list }]]);
        return true;
    }

    // ===== View (zoom / pan) =====
    function sizeCanvas() {
        view.W = wrap.clientWidth;
        view.H = wrap.clientHeight;
        view.dpr = window.devicePixelRatio || 1;
        canvas.width = Math.round(view.W * view.dpr);
        canvas.height = Math.round(view.H * view.dpr);
    }

    function computeGutter() {
        ctx.font = `11px ${C.mono}`;
        gutter = Math.max(40, Math.ceil(ctx.measureText('0'.repeat(app.code.m)).width) + 22);
    }

    // Fit each axis independently, so a trellis with many states and few
    // transitions (or the opposite) fills the whole canvas.
    function fitView() {
        if (!app.code || view.W === 0) { view.needsFit = true; return; }
        const margin = 26;
        const ww = app.T * DX;
        const wh = (app.code.S - 1) * DY;
        const aw = Math.max(40, view.W - gutter - 2 * margin);
        const ah = Math.max(40, view.H - TOP - 2 * margin);
        view.kx = Math.min(aw / ww, 2.5);
        view.ky = Math.min(ah / wh, 2.5);
        view.minKx = Math.min(view.kx * 0.5, 0.05);
        view.minKy = Math.min(view.ky * 0.5, 0.05);
        view.ox = gutter + margin + (aw - ww * view.kx) / 2;
        view.oy = TOP + margin + (ah - wh * view.ky) / 2;
        view.needsFit = false;
    }

    function zoomAt(px, py, fx, fy) {
        const kx = clamp(view.kx * fx, view.minKx, MAX_ZOOM);
        const ky = clamp(view.ky * fy, view.minKy, MAX_ZOOM);
        view.ox = px - (px - view.ox) * (kx / view.kx);
        view.oy = py - (py - view.oy) * (ky / view.ky);
        view.kx = kx;
        view.ky = ky;
        draw();
    }

    function centerOnTransition(t) {
        const x = view.ox + (t + 0.5) * DX * view.kx;
        if (x < gutter + 30 || x > view.W - 30) {
            view.ox += gutter + (view.W - gutter) / 2 - x;
            draw();
        }
    }

    const X = t => view.ox + t * DX * view.kx;
    const Y = s => view.oy + s * DY * view.ky;
    const kMin = () => Math.min(view.kx, view.ky);
    const nodeRadius = () => clamp(NODE_R * kMin(), 1.2, 11);

    // ===== Theme =====
    function readTheme() {
        const cs = getComputedStyle(document.documentElement);
        const get = name => cs.getPropertyValue(`--${name}`).trim();
        C = {
            canvas: get('canvas'), gutter: get('gutter'), fg: get('fg'), muted: get('muted'),
            border: get('border'), grid: get('grid'), node: get('node'),
            nodeStroke: get('node-stroke'), pathNode: get('path-node'),
            c0: get('c0'), c1: get('c1'), accentSoft: get('accent-soft'), tail: get('tail'),
            mono: get('mono') || 'monospace',
        };
    }

    // ===== Drawing =====
    function draw() {
        const { W, H, dpr } = view;
        ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
        ctx.fillStyle = C.canvas;
        ctx.fillRect(0, 0, W, H);
        if (!app.enc) return;

        const { code, N, T, term, enc } = app;
        const { S, m, n, next } = code;
        const uAll = enc.uAll;
        const valid = validFn();
        const sx = DX * view.kx, sy = DY * view.ky;

        // Visible ranges (columns and rows)
        const t0 = clamp(Math.floor((gutter - view.ox) / sx) - 1, 0, T);
        const t1 = clamp(Math.ceil((W - view.ox) / sx) + 1, 0, T);
        const s0 = clamp(Math.floor((TOP - view.oy) / sy) - 1, 0, S - 1);
        const s1 = clamp(Math.ceil((H - view.oy) / sy) + 1, 0, S - 1);

        // Zero-tail: shade the tail transitions
        if (term === 'zt') {
            ctx.fillStyle = C.tail;
            ctx.fillRect(X(N), TOP, X(T) - X(N), H - TOP);
        }

        // Highlighted transition band
        if (app.hlT >= 0 && app.hlBand) {
            ctx.fillStyle = C.accentSoft;
            ctx.fillRect(X(app.hlT), TOP, sx, H - TOP);
        }

        // Column guides
        if (sx >= 8) {
            ctx.strokeStyle = C.grid;
            ctx.lineWidth = 1;
            ctx.beginPath();
            for (let t = t0; t <= t1; t++) {
                const x = Math.round(X(t)) + 0.5;
                ctx.moveTo(x, TOP);
                ctx.lineTo(x, H);
            }
            ctx.stroke();
        }

        // All branches, faint
        if (sx >= 2.5) {
            ctx.lineWidth = Math.min(sx, sy) < 25 ? 0.75 : 1.15;
            ctx.globalAlpha = 0.32;
            for (const b of [0, 1]) {
                ctx.strokeStyle = b ? C.c1 : C.c0;
                ctx.beginPath();
                for (let t = t0; t < t1; t++) {
                    const xa = X(t), xb = X(t + 1);
                    for (let s = 0; s < S; s++) {
                        const s2 = next[2 * s + b];
                        if (!valid(t, s) || !valid(t + 1, s2)) continue;
                        const ya = Y(s), yb = Y(s2);
                        if ((ya < TOP && yb < TOP) || (ya > H && yb > H)) continue;
                        ctx.moveTo(xa, ya);
                        ctx.lineTo(xb, yb);
                    }
                }
                ctx.stroke();
            }
            ctx.globalAlpha = 1;
        }

        const lw = clamp(3 * Math.sqrt(kMin()), 1.5, 5);

        // Previous path (ghost), only where it differs from the current one
        const prev = showPrev ? app.prev : null;
        if (prev) {
            ctx.globalAlpha = 0.3;
            ctx.lineWidth = lw * 1.8;
            ctx.lineCap = 'round';
            for (const b of [0, 1]) {
                ctx.strokeStyle = b ? C.c1 : C.c0;
                ctx.beginPath();
                for (let t = t0; t < t1; t++) {
                    if (prev.uAll[t] !== b || !ghostAt(prev, enc, t)) continue;
                    ctx.moveTo(X(t), Y(prev.states[t]));
                    ctx.lineTo(X(t + 1), Y(prev.states[t + 1]));
                }
                ctx.stroke();
            }
            ctx.globalAlpha = 1;
        }

        // Encoder path
        ctx.lineWidth = lw;
        ctx.lineCap = 'round';
        for (const b of [0, 1]) {
            ctx.strokeStyle = b ? C.c1 : C.c0;
            ctx.beginPath();
            for (let t = t0; t < t1; t++) {
                if (uAll[t] !== b) continue;
                ctx.moveTo(X(t), Y(enc.states[t]));
                ctx.lineTo(X(t + 1), Y(enc.states[t + 1]));
            }
            ctx.stroke();
        }
        ctx.lineCap = 'butt';

        // Nodes off the path
        const r = nodeRadius();
        if (r >= 2.5) {
            ctx.fillStyle = C.node;
            ctx.strokeStyle = C.nodeStroke;
            ctx.lineWidth = 1;
            ctx.beginPath();
            for (let t = t0; t <= t1; t++) {
                const x = X(t);
                for (let s = s0; s <= s1; s++) {
                    if (enc.states[t] === s || !valid(t, s)) continue;
                    ctx.moveTo(x + r, Y(s));
                    ctx.arc(x, Y(s), r, 0, 2 * Math.PI);
                }
            }
            ctx.fill();
            ctx.stroke();
        }

        const rp = Math.max(r, 2);

        // Ghost nodes of the previous path
        if (prev) {
            ctx.globalAlpha = 0.35;
            ctx.fillStyle = C.pathNode;
            ctx.beginPath();
            for (let t = t0; t <= t1; t++) {
                const ps = prev.states[t];
                if (ps === enc.states[t]) continue;
                ctx.moveTo(X(t) + rp, Y(ps));
                ctx.arc(X(t), Y(ps), rp, 0, 2 * Math.PI);
            }
            ctx.fill();
            ctx.globalAlpha = 1;
        }

        // Nodes on the path
        ctx.fillStyle = C.pathNode;
        ctx.beginPath();
        for (let t = t0; t <= t1; t++) {
            const x = X(t), y = Y(enc.states[t]);
            ctx.moveTo(x + rp, y);
            ctx.arc(x, y, rp, 0, 2 * Math.PI);
        }
        ctx.fill();

        // Tailbiting: mark the shared start/end node
        if (term === 'tb' && rp >= 3) {
            ctx.strokeStyle = C.pathNode;
            ctx.lineWidth = 1.5;
            ctx.setLineDash([3, 3]);
            ctx.beginPath();
            for (const t of [0, T]) {
                if (t < t0 || t > t1) continue;
                ctx.moveTo(X(t) + rp + 4, Y(enc.states[t]));
                ctx.arc(X(t), Y(enc.states[t]), rp + 4, 0, 2 * Math.PI);
            }
            ctx.stroke();
            ctx.setLineDash([]);
        }

        // Hover ring
        if (app.hover) {
            const { t, s } = app.hover;
            ctx.strokeStyle = C.fg;
            ctx.lineWidth = 2;
            ctx.beginPath();
            ctx.arc(X(t), Y(s), Math.max(r, 4) + 3, 0, 2 * Math.PI);
            ctx.stroke();
        }

        // Branch labels "input/output" along the path
        if (sx >= 58) {
            const fs = clamp(10 + kMin() * 1.5, 10, 13);
            ctx.font = `${fs}px ${C.mono}`;
            ctx.textAlign = 'center';
            ctx.textBaseline = 'bottom';
            ctx.lineJoin = 'round';
            for (let t = t0; t < t1; t++) {
                const mx = (X(t) + X(t + 1)) / 2;
                const my = (Y(enc.states[t]) + Y(enc.states[t + 1])) / 2 - lw;
                const label = `${uAll[t]}/${bin(enc.outs[t], n)}`;
                ctx.lineWidth = 4;
                ctx.strokeStyle = C.canvas;
                ctx.strokeText(label, mx, my);
                ctx.fillStyle = uAll[t] ? C.c1 : C.c0;
                ctx.fillText(label, mx, my);
            }
        }

        // Gutter (state labels) and top strip (time indices)
        ctx.fillStyle = C.gutter;
        ctx.fillRect(0, 0, gutter, H);
        ctx.fillRect(0, 0, W, TOP);
        ctx.strokeStyle = C.border;
        ctx.lineWidth = 1;
        ctx.beginPath();
        ctx.moveTo(gutter + 0.5, 0); ctx.lineTo(gutter + 0.5, H);
        ctx.moveTo(0, TOP + 0.5); ctx.lineTo(W, TOP + 0.5);
        ctx.stroke();

        ctx.font = `11px ${C.mono}`;
        ctx.textBaseline = 'middle';

        ctx.textAlign = 'right';
        const sStride = niceStride(13 / sy);
        for (let s = s0; s <= s1; s++) {
            const y = Y(s);
            const hovered = app.hover && app.hover.s === s;
            if (s % sStride !== 0 && !hovered) continue;
            if (y < TOP + 6 || y > H - 3) continue;
            ctx.fillStyle = hovered ? C.fg : C.muted;
            ctx.fillText(bin(s, m), gutter - 9, y);
        }

        ctx.textAlign = 'center';
        const tStride = niceStride(28 / sx);
        for (let t = t0; t <= t1; t++) {
            const hovered = app.hover && app.hover.t === t;
            if (t % tStride !== 0 && !hovered) continue;
            const x = X(t);
            if (x < gutter + 8 || x > W - 6) continue;
            ctx.fillStyle = hovered ? C.fg : C.muted;
            ctx.fillText(String(t), x, TOP / 2);
        }

        ctx.fillStyle = C.gutter;
        ctx.fillRect(0, 0, gutter, TOP);
        ctx.fillStyle = C.muted;
        ctx.textAlign = 'center';
        ctx.fillText('s \\ t', gutter / 2, TOP / 2);
    }

    // ===== Hit testing & tooltip =====
    function hitTest(px, py) {
        if (!app.enc || px < gutter || py < TOP) return null;
        const t = Math.round((px - view.ox) / (DX * view.kx));
        const s = Math.round((py - view.oy) / (DY * view.ky));
        if (t < 0 || t > app.T || s < 0 || s >= app.code.S) return null;
        if (!validFn()(t, s)) return null;
        const d = Math.hypot(px - X(t), py - Y(s));
        return d <= Math.max(nodeRadius() + 4, 7) ? { t, s } : null;
    }

    // Which axis strip (if any) is under the pointer.
    function overAxis(p) {
        if (p.y < TOP && p.x > gutter) return 'x';
        if (p.x < gutter && p.y > TOP) return 'y';
        return null;
    }

    function showTooltip(hit, p) {
        const { code, N, T, term, enc } = app;
        const { m, n, next, out } = code;
        const { t, s } = hit;
        const tb = term === 'tb';
        const tc = tb && t === N ? 0 : t;
        const onPath = enc.states[t] === s;
        const inTail = !tb && t >= N && t < T;
        const atEnd = !tb && t === T;

        let html = `<div><b>t = ${t}</b>${tb && t === N ? ` <span class="dim">${tr('ttSame')}</span>` : ''}`
            + ` &middot; ${tr('ttState')} <span class="mono">${bin(s, m)}</span></div>`;

        if (atEnd) {
            html += `<div class="dim">${tr('ttEnd')}</div>`;
        } else {
            const forced = (next[2 * s] >> (m - 1)) & 1;   // tail input
            for (const b of [0, 1]) {
                if (inTail && b !== forced) continue;
                const i = 2 * s + b;
                const taken = onPath && enc.uAll[tc] === b;
                html += `<div class="mono"${taken ? '' : ' style="opacity:.6"'}>`
                    + `<span style="color:${b ? C.c1 : C.c0}">${b}/${bin(out[i], n)}</span>`
                    + ` &rarr; ${bin(next[i], m)}${taken ? ' &#9664;' : ''}</div>`;
            }
            let action;
            if (inTail && onPath) action = tr('ttTail');
            else if (onPath) action = tr('ttFlip', { i: tc, a: enc.uAll[tc], b: 1 - enc.uAll[tc] });
            else action = tr('ttRoute', { m });
            html += `<div class="dim">${action}</div>`;
        }

        tooltip.innerHTML = html;
        tooltip.hidden = false;
        const tw = tooltip.offsetWidth, th = tooltip.offsetHeight;
        let x = p.x + 16, y = p.y + 16;
        if (x + tw > view.W - 4) x = p.x - tw - 12;
        if (y + th > view.H - 4) y = p.y - th - 12;
        tooltip.style.left = `${Math.max(4, x)}px`;
        tooltip.style.top = `${Math.max(4, y)}px`;
    }

    function hover(p) {
        const hit = p ? hitTest(p.x, p.y) : null;
        const axis = p ? overAxis(p) : null;
        const prev = app.hover;
        app.hover = hit;
        canvas.classList.toggle('over-node', !!hit);
        canvas.classList.toggle('over-time', axis === 'x');
        canvas.classList.toggle('over-states', axis === 'y');
        if (hit) showTooltip(hit, p); else tooltip.hidden = true;

        const changed = !hit !== !prev || (hit && (hit.t !== prev.t || hit.s !== prev.s));
        if (changed) {
            const onPath = hit && app.enc.states[hit.t] === hit.s;
            setHighlight(onPath && hit.t < app.T ? hit.t : -1, false);
            draw();
        }
    }

    // ===== Output panel =====
    const outEls = { summary: $('summary'), input: $('input-bits'), code: $('codeword'), steps: $('steps') };
    let hlEls = [];

    function renderOutput() {
        if (!app.enc) return;
        const { code, N, T, term, enc } = app;
        const { K, m, S, n, gens, tokens, rec } = code;
        const mono = x => `<span class="mono">${x}</span>`;
        let weight = 0;
        for (let t = 0; t < T; t++) weight += popcount(enc.outs[t]);

        const rows = [
            [tr('sumCode'), term === 'tb'
                ? tr('sumCodeTB', { n, K, m, S })
                : tr('sumCodeZT', { N, M: T * n, r: (N / (T * n)).toFixed(3), K, m, S })],
            [tr('sumEnc'), tr(rec ? 'sumEncRSC' : 'sumEncFF')],
            [tr('sumGens'), tokens.map((tok, i) => `${mono(tok)}<sub>8</sub> = ${mono(bin(gens[i], K))}`
                + (rec && i === 0 ? ` <span class="dim">(${tr('sumFeedback')})</span>` : '')).join(', ')
                + ` <span class="dim">${tr('sumGensNote')}</span>`],
            [tr('sumTerm'), (term === 'tb'
                ? `${tr('sumTermTB')} ${mono(bin(enc.states[0], m))}`
                : `${tr('sumTermZT', { m })} ${mono(bin(0, m))}`)
                + ` <span class="dim">${tr('sumStateNote')}</span>`],
        ];
        if (rec) rows.push([tr('sumRSTB'), fmtBad(code)]);
        rows.push(
            [tr('sumLen'), term === 'tb' ? tr('sumLenTB', { N, M: N * n }) : tr('sumLenZT', { N, m, M: T * n })],
            [tr('sumWeight'), String(weight)],
        );
        outEls.summary.innerHTML = rows.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join('');

        let inHtml = '', cwHtml = '', rowsHtml = '';
        for (let t = 0; t < T; t++) {
            const b = enc.uAll[t];
            const tail = t >= N;
            const c = (b ? 'b1' : 'b0') + (tail ? ' tail' : '');
            const o = bin(enc.outs[t], n);
            inHtml += `<span class="${c}" data-t="${t}" title="u[${t}]">${b}</span>`;
            cwHtml += `<span class="${c}" data-t="${t}" title="t = ${t}">${o}</span>`;
            rowsHtml += `<tr data-t="${t}"${tail ? ' class="tail"' : ''}><td>${t}</td><td>${bin(enc.states[t], m)}</td>`
                + `<td class="u${b}">${b}</td><td>${o}</td><td>${bin(enc.states[t + 1], m)}</td></tr>`;
        }
        outEls.input.innerHTML = inHtml;
        outEls.code.innerHTML = cwHtml;
        outEls.steps.innerHTML = `<thead><tr><th>t</th><th>${tr('thState')}</th><th>${tr('thInput')}</th>`
            + `<th>${tr('thOutput')}</th><th>${tr('thNext')}</th></tr></thead><tbody>${rowsHtml}</tbody>`;
        hlEls = [];
        if (app.hlT >= 0) setHighlight(app.hlT, app.hlBand);
    }

    function setHighlight(t, band) {
        for (const el of hlEls) el.classList.remove('hl');
        hlEls = [];
        app.hlT = t;
        app.hlBand = band && t >= 0;
        if (t < 0) return;
        for (const root of [outEls.input, outEls.code, outEls.steps]) {
            const el = root.querySelector(`[data-t="${t}"]`);
            if (el) { el.classList.add('hl'); hlEls.push(el); }
        }
    }

    for (const root of [outEls.input, outEls.code, outEls.steps]) {
        root.addEventListener('mouseover', e => {
            const el = e.target.closest('[data-t]');
            if (!el) return;
            const t = Number(el.dataset.t);
            if (t !== app.hlT || !app.hlBand) { setHighlight(t, true); draw(); }
        });
        root.addEventListener('mouseleave', () => { setHighlight(-1, false); draw(); });
        root.addEventListener('click', e => {
            const el = e.target.closest('[data-t]');
            if (el) centerOnTransition(Number(el.dataset.t));
        });
    }

    copyBtn.addEventListener('click', async () => {
        const bits = Array.from(app.enc.outs, o => bin(o, app.code.n)).join('');
        try {
            await navigator.clipboard.writeText(bits);
            copyBtn.textContent = tr('copied');
        } catch {
            copyBtn.textContent = tr('copyFailed');
        }
        setTimeout(() => { copyBtn.textContent = tr('copy'); }, 1200);
    });

    // ===== Minimum distance =====
    // Tailbiting: a nonzero codeword either visits state 0 or it does not.
    //  - If it does, rotate it so that it leaves state 0 at t = 0. It is then
    //    a detour 0 -> 0 (possibly followed by more), so its weight is at least
    //    that of the lightest detour of length <= N, which padded with zeros
    //    is itself a codeword: the lowest-weight RTZ path.
    //  - If it does not, it is a closed walk of length N avoiding state 0:
    //    a TB cycle. Rotating it to start at its smallest state s0, it suffices
    //    to search walks s0 -> s0 that only visit states >= s0.
    // Zero-tail: codewords are exactly the paths 0 -> 0 of length N + m (the
    // tail inputs are the only ones that end in 0), so only the RTZ part remains.
    // Both are exact min-sum (Viterbi) searches; the cycle search is pruned by
    // the best weight found so far. This holds for recursive encoders as well.
    const dmin = { status: 'idle', pct: 0, res: null };
    const dminEls = { run: $('dmin-run'), result: $('dmin-result'), note: $('dmin-note') };
    let dminJob = 0;

    // Lightest path s0 -> s0 in exactly L steps through states >= minState.
    // firstBit >= 0 forces the first input bit. Paths of weight >= bound are pruned.
    function closedSearch(code, wt, L, s0, minState, bound, firstBit, keepTrace) {
        const { S, next } = code;
        let cur = new Int32Array(S).fill(INF);
        let nxt = new Int32Array(S).fill(INF);
        const pred = keepTrace ? new Int16Array(L * S) : null;
        let act = [s0];
        cur[s0] = 0;
        for (let t = 0; t < L; t++) {
            const nact = [];
            for (const s of act) {
                const ms = cur[s];
                for (let b = 0; b < 2; b++) {
                    if (t === 0 && firstBit >= 0 && b !== firstBit) continue;
                    const i = 2 * s + b;
                    const s2 = next[i];
                    if (s2 < minState) continue;
                    const mm = ms + wt[i];
                    if (mm >= bound) continue;
                    if (nxt[s2] === INF) nact.push(s2);
                    if (mm < nxt[s2]) {
                        nxt[s2] = mm;
                        if (pred) pred[t * S + s2] = s;
                    }
                }
            }
            for (const s of act) cur[s] = INF;
            [cur, nxt] = [nxt, cur];
            act = nact;
            if (!act.length) return { w: INF };
        }
        const w = cur[s0];
        if (w >= INF || !pred) return { w };
        const states = new Int32Array(L + 1);
        states[L] = s0;
        for (let t = L - 1; t >= 0; t--) states[t] = pred[t * S + states[t + 1]];
        return { w, states };
    }

    // Recover the information bits of a traced path, and its first return to 0.
    function withInputs(code, r, nInfo) {
        if (!r.states) return r;
        const L = r.states.length - 1;
        const u = new Uint8Array(nInfo);
        for (let t = 0; t < nInfo; t++) {
            const i = 2 * r.states[t];
            u[t] = code.next[i] === r.states[t + 1] ? 0 : 1;
        }
        let ret = 0;
        for (let t = 1; t <= L; t++) if (r.states[t] === 0) { ret = t; break; }
        return { ...r, u, L: ret };
    }

    function scheduleDmin(force) {
        const job = ++dminJob;
        const { code, N, T, term } = app;
        dmin.res = null;
        const cost = term === 'tb' ? code.S * code.S * N : code.S * T;
        if (!force && cost > 4e7) {
            dmin.status = 'idle';
            renderDmin();
            return;
        }
        dmin.status = 'running';
        dmin.pct = 0;
        renderDmin();
        runDmin(code, N, term, job);
    }

    async function runDmin(code, N, term, job) {
        const { S, out } = code;
        const wt = new Int32Array(2 * S);
        for (let i = 0; i < 2 * S; i++) wt[i] = popcount(out[i]);

        if (term === 'zt') {
            const rtz = closedSearch(code, wt, N + code.m, 0, 0, INF, 1, true);
            if (job !== dminJob) return;
            dmin.res = { term, rtz: withInputs(code, rtz, N), cyc: null };
            dmin.status = 'done';
            renderDmin();
            return;
        }

        const rtz = closedSearch(code, wt, N, 0, 0, INF, 1, true);

        let best = INF, bestS = -1, last = performance.now();
        for (let s0 = 1; s0 < S && best > 0; s0++) {
            const r = closedSearch(code, wt, N, s0, s0, best, -1, false);
            if (r.w < best) { best = r.w; bestS = s0; }
            if (performance.now() - last > 30) {
                dmin.pct = Math.round((100 * s0) / S);
                renderDmin();
                await new Promise(res => setTimeout(res, 0));
                if (job !== dminJob) return;   // inputs changed: abandon
                last = performance.now();
            }
        }
        const cyc = bestS >= 0 ? closedSearch(code, wt, N, bestS, bestS, best + 1, -1, true) : { w: INF };

        if (job !== dminJob) return;
        dmin.res = { term, rtz: withInputs(code, rtz, N), cyc: withInputs(code, cyc, N) };
        dmin.status = 'done';
        renderDmin();
    }

    function renderDmin() {
        if (!app.code) return;
        dminEls.note.textContent = tr(app.term === 'zt' ? 'dminNoteZT' : 'dminNoteTB');
        dminEls.run.disabled = dmin.status === 'running';
        const el = dminEls.result;
        if (dmin.status !== 'done') {
            const msg = dmin.status === 'running' ? tr('dminComputing', { pct: dmin.pct }) : tr('dminLarge');
            el.innerHTML = `<p class="dim">${msg}</p>`;
            return;
        }
        const { rtz, cyc } = dmin.res;
        const d = Math.min(rtz.w, cyc ? cyc.w : INF);
        const tag = r => (cyc && r.w === d ? ' <span class="tag">= d<sub>min</sub></span>' : '');
        const show = key => ` <button type="button" class="small" data-show="${key}">${tr('dminShow')}</button>`;
        const rtzTxt = rtz.w < INF
            ? tr('dminRtzVal', { w: rtz.w, L: rtz.L }) + tag(rtz) + show('rtz')
            : tr('dminNoneRtz', { L: app.code.m + 1 });
        let html = '<dl class="summary">'
            + `<dt>d<sub>min</sub></dt><dd><b class="dmin-value">${d < INF ? d : '—'}</b></dd>`
            + `<dt>${tr('dminRtz')}</dt><dd>${rtzTxt}</dd>`;
        if (cyc) {
            const cycTxt = cyc.w < INF
                ? tr('dminCycleVal', { w: cyc.w }) + tag(cyc) + show('cyc')
                : tr('dminNone');
            html += `<dt>${tr('dminCycle')}</dt><dd>${cycTxt}</dd>`;
        }
        el.innerHTML = `${html}</dl>`;
    }

    dminEls.run.addEventListener('click', () => scheduleDmin(true));
    dminEls.result.addEventListener('click', e => {
        const btn = e.target.closest('[data-show]');
        if (!btn || !dmin.res) return;
        const r = dmin.res[btn.dataset.show];
        if (!r || !r.u) return;
        msgIn.value = r.u.join('');
        applyInputs();
        setStatus([['dminShown', { w: r.w }]]);
    });

    // ===== Export (TikZ, SVG, …) =====
    // buildScene() turns the current trellis into a format-neutral list of things
    // to draw (in trellis units: x = transitions, y = states, origin at the
    // top-left node of the exported range). Each format in EXPORTERS renders that
    // scene to text. To add a format:
    //   1. add an entry to EXPORTERS (id, label, ext, mime, note, render, preview?);
    //      it appears automatically as a choice in the dialog's format switch;
    //   2. for format-specific options, add an input with data-opt="name" to
    //      #export-options, wrapped in an element with data-formats="<id>"; it
    //      reaches render() as opts.name.
    const EXPORTERS = [
        {
            id: 'tikz', label: 'TikZ', ext: 'tex', mime: 'text/x-tex',
            render: renderTikz,
            note: o => tr(o.standalone ? 'tikzNoteStandalone' : 'tikzNote'),
        },
        {
            id: 'svg', label: 'SVG', ext: 'svg', mime: 'image/svg+xml',
            render: renderSvg,
            preview: true,          // the output can be shown as-is in the dialog
            note: () => tr('svgNote'),
        },
    ];

    // Print colours shared by the exporters (light theme, as in the TikZ output).
    const EXPORT_COL = ['#2563eb', '#dc2626'];

    const exp = {
        dialog: $('export-dialog'),
        formats: $('export-formats'),
        options: $('export-options'),
        preview: $('export-preview'),
        code: $('export-code'),
        info: $('export-info'),
        labels: $('export-labels'),
        prev: $('export-prev'),
        copy: $('export-copy'),
        download: $('export-download'),
        format: EXPORTERS[0].id,    // last format used, kept while the page is open
    };
    const exporter = () => EXPORTERS.find(e => e.id === exp.format) ?? EXPORTERS[0];

    for (const e of EXPORTERS) {
        const lab = document.createElement('label');
        const radio = Object.assign(document.createElement('input'), { type: 'radio', name: 'export-format', value: e.id });
        const span = document.createElement('span');
        span.textContent = e.label;
        lab.append(radio, span);
        exp.formats.append(lab);
    }

    // Collects every [data-opt] input of the dialog into { name: value }.
    function exportOpts() {
        const o = {};
        for (const el of exp.options.querySelectorAll('[data-opt]')) {
            if (el.type === 'radio') { if (el.checked) o[el.dataset.opt] = el.value; }
            else if (el.type === 'checkbox') o[el.dataset.opt] = el.checked;
            else o[el.dataset.opt] = el.value;
        }
        return o;
    }

    // Columns and rows fully inside the canvas (falls back to the whole trellis).
    function exportRange(scope) {
        const { T, code } = app;
        const S = code.S;
        if (scope === 'visible') {
            const sx = DX * view.kx, sy = DY * view.ky, eps = 1e-6;
            const tA = clamp(Math.ceil((gutter - view.ox) / sx - eps), 0, T);
            const tB = clamp(Math.floor((view.W - view.ox) / sx + eps), 0, T);
            const sA = clamp(Math.ceil((TOP - view.oy) / sy - eps), 0, S - 1);
            const sB = clamp(Math.floor((view.H - view.oy) / sy + eps), 0, S - 1);
            if (tB > tA && sB >= sA) return { tA, tB, sA, sB };
        }
        return { tA: 0, tB: T, sA: 0, sB: S - 1 };
    }

    // Format-neutral description of the picture. Coordinates are in trellis
    // units relative to (tA, sA); y grows downwards (state 0 at the top).
    // xu / yu give the suggested size of one unit in cm.
    function buildScene({ scope, branches, labels, prev: withPrev }) {
        const { code, N, T, term, enc } = app;
        const prev = withPrev ? app.prev : null;
        const { m, n, next, tokens, K, S, rec } = code;
        const uAll = enc.uAll;
        const valid = validFn();
        const { tA, tB, sA, sB } = exportRange(scope);
        const cols = tB - tA, rows = sB - sA + 1;
        const inRows = s => s >= sA && s <= sB;
        const seg = (t, s, s2, b) => ({ x1: t - tA, y1: s - sA, x2: t + 1 - tA, y2: s2 - sA, b });
        const codeword = Array.from(enc.outs, o => bin(o, n)).join(' ');
        const kind = `${rec ? 'recursive systematic' : 'feedforward'}, ${term === 'tb' ? 'tailbiting' : `zero-tail (${m} tail transitions)`}`;

        const sc = {
            cols, rows,
            xu: clamp(16 / cols, 0.4, 1.6),                     // cm per transition
            yu: clamp(12 / Math.max(rows - 1, 1), 0.25, 0.8),   // cm per state
            header: [
                `Trellis of the convolutional code (${tokens.join(', ')})_8: ${kind}`,
                `K = ${K}, ${S} states, ${n} output bits per transition${rec ? `, feedback polynomial ${tokens[0]}_8` : ''}`,
                'Generated by the trellis explorer.',
                `Inputs   u = ${uAll.join('')}`,
                `Codeword c = ${codeword}`,
                `Shown: t = ${tA}..${tB}, states ${bin(sA, m)}..${bin(sB, m)} (state bits: most recent first)`,
            ],
            tail: null,         // { x1, x2 }: shaded zero-tail band
            timeLabels: [],     // { x, text }: above the top row
            stateLabels: [],    // { y, text }: left of the first column
            branches: [],       // { x1, y1, x2, y2, b }
            prev: [],           // same, previous path where it differs
            path: [],           // same + label (string or null)
            states: [],         // { x, y, on }
            prevStates: [],     // { x, y }
            rings: [],          // { x, y }: tailbiting start/end state
        };

        if (term === 'zt' && tB > N) sc.tail = { x1: Math.max(N, tA) - tA, x2: tB - tA };

        const tStride = niceStride(cols / 40);
        for (let t = tA; t <= tB; t++) {
            if (t % tStride === 0) sc.timeLabels.push({ x: t - tA, text: String(t) });
        }
        const sStride = niceStride(rows / 40);
        for (let s = sA; s <= sB; s++) {
            if (s % sStride === 0) sc.stateLabels.push({ y: s - sA, text: bin(s, m) });
        }

        if (branches) {
            for (let t = tA; t < tB; t++) {
                for (let s = sA; s <= sB; s++) {
                    if (!valid(t, s)) continue;
                    for (const b of [0, 1]) {
                        const s2 = next[2 * s + b];
                        if (inRows(s2) && valid(t + 1, s2)) sc.branches.push(seg(t, s, s2, b));
                    }
                }
            }
        }

        if (prev) {
            for (let t = tA; t < tB; t++) {
                const s = prev.states[t], s2 = prev.states[t + 1];
                if (ghostAt(prev, enc, t) && inRows(s) && inRows(s2)) sc.prev.push(seg(t, s, s2, prev.uAll[t]));
            }
        }

        for (let t = tA; t < tB; t++) {
            const s = enc.states[t], s2 = enc.states[t + 1];
            if (!inRows(s) || !inRows(s2)) continue;
            sc.path.push({ ...seg(t, s, s2, uAll[t]), label: labels ? `${uAll[t]}/${bin(enc.outs[t], n)}` : null });
        }

        for (let t = tA; t <= tB; t++) {
            for (let s = sA; s <= sB; s++) {
                if (valid(t, s)) sc.states.push({ x: t - tA, y: s - sA, on: enc.states[t] === s });
            }
        }
        if (prev) {
            for (let t = tA; t <= tB; t++) {
                const ps = prev.states[t];
                if (ps !== enc.states[t] && inRows(ps)) sc.prevStates.push({ x: t - tA, y: ps - sA });
            }
        }

        const s0 = enc.states[0];
        if (term === 'tb' && inRows(s0)) {
            for (const t of [0, T]) {
                if (t >= tA && t <= tB) sc.rings.push({ x: t - tA, y: s0 - sA });
            }
        }
        return sc;
    }

    // ----- TikZ -----
    function renderTikz(sc, { standalone }) {
        const f2 = v => String(+v.toFixed(2));
        const P = (x, y) => `(${x},${y})`;
        const L = [
            ...sc.header.map(h => `% ${h}`),
            standalone ? '% Standalone document: compile with pdflatex.' : '% Requires \\usepackage{tikz}.',
            ...(standalone ? ['\\documentclass[tikz, border=4pt]{standalone}'] : []),
            '\\definecolor{in0}{RGB}{37,99,235}  % input 0',
            '\\definecolor{in1}{RGB}{220,38,38}  % input 1',
            ...(standalone ? ['\\begin{document}'] : []),
            `\\begin{tikzpicture}[x=${f2(sc.xu)}cm, y=-${f2(sc.yu)}cm,`,
            '  branch0/.style={in0, opacity=0.35, line width=0.4pt},',
            '  branch1/.style={in1, opacity=0.35, line width=0.4pt},',
            '  path0/.style={in0, line width=1.4pt, line cap=round},',
            '  path1/.style={in1, line width=1.4pt, line cap=round},',
            '  prev0/.style={in0, opacity=0.3, line width=2.5pt, line cap=round},',
            '  prev1/.style={in1, opacity=0.3, line width=2.5pt, line cap=round},',
            '  state/.style={circle, draw=black!45, fill=white, inner sep=0pt, minimum size=4pt},',
            '  on path/.style={circle, fill=black, inner sep=0pt, minimum size=5pt},',
            '  branch label/.style={font=\\scriptsize\\ttfamily, fill=white, inner sep=1pt},',
            '  axis label/.style={font=\\scriptsize\\ttfamily, text=black!60},',
            ']',
        ];

        if (sc.tail) {
            L.push('% Tail transitions');
            L.push(`\\fill[black!6] (${sc.tail.x1},-0.5) rectangle (${sc.tail.x2},${sc.rows - 0.5});`);
        }

        L.push('% Time indices');
        for (const { x, text } of sc.timeLabels) L.push(`\\node[axis label, anchor=south, yshift=6pt] at ${P(x, 0)} {${text}};`);
        L.push('% State labels');
        for (const { y, text } of sc.stateLabels) L.push(`\\node[axis label, anchor=east, xshift=-6pt] at ${P(0, y)} {${text}};`);

        if (sc.branches.length) {
            L.push('% All branches (blue: input 0, red: input 1)');
            for (const e of sc.branches) L.push(`\\draw[branch${e.b}] ${P(e.x1, e.y1)} -- ${P(e.x2, e.y2)};`);
        }

        if (sc.prev.length) {
            L.push('% Previous path (only where it differs from the current one)');
            for (const e of sc.prev) L.push(`\\draw[prev${e.b}] ${P(e.x1, e.y1)} -- ${P(e.x2, e.y2)};`);
        }

        L.push('% Encoder path');
        for (const e of sc.path) {
            const lab = e.label ? ` node[midway, branch label, text=in${e.b}] {${e.label}}` : '';
            L.push(`\\draw[path${e.b}] ${P(e.x1, e.y1)} -- ${P(e.x2, e.y2)}${lab};`);
        }

        L.push('% States');
        for (const s of sc.states) L.push(`\\node[${s.on ? 'on path' : 'state'}] at ${P(s.x, s.y)} {};`);
        if (sc.prevStates.length) {
            L.push('% Previous path states');
            for (const s of sc.prevStates) L.push(`\\node[on path, opacity=0.35] at ${P(s.x, s.y)} {};`);
        }

        if (sc.rings.length) {
            L.push('% Tailbiting: the path starts and ends in the same state');
            for (const r of sc.rings) L.push(`\\draw[black!70, dashed] ${P(r.x, r.y)} circle (4.5pt);`);
        }

        L.push('\\end{tikzpicture}');
        if (standalone) L.push('\\end{document}');
        return `${L.join('\n')}\n`;
    }

    // ----- SVG -----
    // 1 SVG unit = 1 pt, with the same sizes as the TikZ styles, so both exports
    // look alike. Plain presentation attributes (no <style>) for portability.
    function renderSvg(sc) {
        const PT = 72 / 2.54;                   // points per cm
        const ux = sc.xu * PT, uy = sc.yu * PT;
        const FS = 7, CW = 0.6 * FS;            // font size, monospace advance
        const f2 = v => String(+v.toFixed(2));
        const X = x => f2(x * ux), Y = y => f2(y * uy);
        const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);

        const half = sc.tail ? uy / 2 : 0;      // the tail band overhangs by half a row
        const labelW = (sc.stateLabels[0]?.text.length ?? 0) * CW;
        const left = 8 + labelW + 4;
        const top = Math.max(8.5 + FS, half) + 4;
        const right = Math.max(4.5, CW * String(sc.timeLabels.at(-1)?.text ?? '').length / 2) + 4;
        const bottom = Math.max(4.5, half) + 4;
        const W = left + sc.cols * ux + right;
        const H = top + (sc.rows - 1) * uy + bottom;

        const line = e => `<line x1="${X(e.x1)}" y1="${Y(e.y1)}" x2="${X(e.x2)}" y2="${Y(e.y2)}"/>`;
        const circle = (p, r) => `<circle cx="${X(p.x)}" cy="${Y(p.y)}" r="${r}"/>`;
        const L = [
            '<?xml version="1.0" encoding="UTF-8"?>',
            ...sc.header.map(h => `<!-- ${h.replace(/--/g, '- -')} -->`),
            `<svg xmlns="http://www.w3.org/2000/svg" width="${f2(W)}pt" height="${f2(H)}pt" viewBox="0 0 ${f2(W)} ${f2(H)}"`,
            `     font-family="DejaVu Sans Mono, Menlo, Consolas, monospace" font-size="${FS}">`,
            `<title>${esc(sc.header[0])}</title>`,
            `<g transform="translate(${f2(left)},${f2(top)})">`,
        ];
        // Segments split by input bit, one <g> per colour.
        const segments = (comment, segs, attrs) => {
            if (!segs.length) return;
            L.push(`<!-- ${comment} -->`);
            for (const b of [0, 1]) {
                const mine = segs.filter(e => e.b === b);
                if (!mine.length) continue;
                L.push(`<g stroke="${EXPORT_COL[b]}" ${attrs}>`, ...mine.map(line), '</g>');
            }
        };

        if (sc.tail) {
            L.push('<!-- Tail transitions -->');
            L.push(`<rect x="${X(sc.tail.x1)}" y="${Y(-0.5)}" width="${X(sc.tail.x2 - sc.tail.x1)}" height="${Y(sc.rows)}" fill="#f0f0f0"/>`);
        }

        L.push('<!-- Time indices -->', '<g fill="#666666" text-anchor="middle">');
        for (const { x, text } of sc.timeLabels) L.push(`<text x="${X(x)}" y="-8.5">${esc(text)}</text>`);
        L.push('</g>', '<!-- State labels -->', '<g fill="#666666" text-anchor="end">');
        for (const { y, text } of sc.stateLabels) L.push(`<text x="-8" y="${Y(y)}" dy="0.35em">${esc(text)}</text>`);
        L.push('</g>');

        segments('All branches (blue: input 0, red: input 1)', sc.branches, 'stroke-width="0.4" stroke-opacity="0.35"');
        segments('Previous path (only where it differs from the current one)', sc.prev,
            'stroke-width="2.5" stroke-opacity="0.3" stroke-linecap="round"');
        segments('Encoder path', sc.path, 'stroke-width="1.4" stroke-linecap="round"');

        const labelled = sc.path.filter(e => e.label);
        if (labelled.length) {
            L.push('<!-- Branch labels (input/outputs) -->', '<g text-anchor="middle">');
            for (const e of labelled) {
                const cx = (e.x1 + e.x2) / 2, cy = (e.y1 + e.y2) / 2;
                const w = e.label.length * CW + 2, h = FS + 2;
                L.push(`<rect x="${f2(cx * ux - w / 2)}" y="${f2(cy * uy - h / 2)}" width="${f2(w)}" height="${h}" fill="#ffffff"/>`);
                L.push(`<text x="${f2(cx * ux)}" y="${f2(cy * uy)}" dy="0.35em" fill="${EXPORT_COL[e.b]}">${esc(e.label)}</text>`);
            }
            L.push('</g>');
        }

        L.push('<!-- States -->', '<g fill="#ffffff" stroke="#8c8c8c" stroke-width="0.4">');
        for (const s of sc.states) if (!s.on) L.push(circle(s, 2));
        L.push('</g>', '<g fill="#000000">');
        for (const s of sc.states) if (s.on) L.push(circle(s, 2.5));
        L.push('</g>');
        if (sc.prevStates.length) {
            L.push('<!-- Previous path states -->', '<g fill="#000000" fill-opacity="0.35">');
            for (const s of sc.prevStates) L.push(circle(s, 2.5));
            L.push('</g>');
        }
        if (sc.rings.length) {
            L.push('<!-- Tailbiting: the path starts and ends in the same state -->');
            L.push('<g fill="none" stroke="#4d4d4d" stroke-width="0.4" stroke-dasharray="3 3">');
            for (const r of sc.rings) L.push(circle(r, 4.5));
            L.push('</g>');
        }

        L.push('</g>', '</svg>');
        return `${L.join('\n')}\n`;
    }

    // ----- Dialog -----
    function updateExport() {
        const ex = exporter();
        const opts = exportOpts();
        for (const el of exp.dialog.querySelectorAll('[data-formats]')) {
            el.hidden = !el.dataset.formats.split(/\s+/).includes(ex.id);
        }
        for (const r of exp.formats.querySelectorAll('input')) r.checked = r.value === ex.id;

        const sc = buildScene(opts);
        const text = ex.render(sc, opts);
        exp.code.value = text;
        exp.dialog.classList.toggle('has-preview', !!ex.preview);
        exp.preview.hidden = !ex.preview;
        if (ex.preview) exp.preview.innerHTML = text;   // generated locally, labels escaped
        else exp.preview.replaceChildren();

        exp.download.textContent = tr('download', { ext: ex.ext });
        const lines = text.split('\n').length - 1;
        const kb = (text.length / 1024).toLocaleString(lang, { maximumFractionDigits: 1 });
        exp.info.textContent = `${tr('exportInfo', { cols: sc.cols, rows: sc.rows, lines, kb })} · ${ex.note(opts)}`;
    }

    // The dialog opens on the last format used; the format is chosen inside it.
    $('export-open').addEventListener('click', () => {
        if (!app.enc) return;
        const { tA, tB } = exportRange(exportOpts().scope);
        exp.labels.checked = tB - tA <= 32;   // labels get unreadable on long spans
        exp.prev.disabled = !app.prev;
        exp.prev.checked = !!app.prev && showPrev;
        updateExport();
        exp.dialog.showModal();
        exp.code.scrollTop = 0;
        exp.preview.scrollTop = 0;
    });

    exp.formats.addEventListener('change', e => {
        if (e.target.name !== 'export-format') return;
        exp.format = e.target.value;
        updateExport();
    });
    exp.options.addEventListener('change', updateExport);

    exp.copy.addEventListener('click', async () => {
        try {
            await navigator.clipboard.writeText(exp.code.value);
            exp.copy.textContent = tr('copied');
        } catch {
            exp.code.select();
            exp.copy.textContent = tr('copyFailed');
        }
        setTimeout(() => { exp.copy.textContent = tr('copy'); }, 1200);
    });

    exp.download.addEventListener('click', () => {
        const ex = exporter();
        const blob = new Blob([exp.code.value], { type: ex.mime });
        const a = document.createElement('a');
        a.href = URL.createObjectURL(blob);
        a.download = `trellis_${app.code.rec ? 'rsc_' : ''}${app.term}_${app.code.tokens.join('-')}_N${app.N}.${ex.ext}`;
        document.body.appendChild(a);
        a.click();
        a.remove();
        setTimeout(() => URL.revokeObjectURL(a.href), 1000);
    });

    // ===== Language =====
    function applyStaticText() {
        document.documentElement.lang = lang;
        document.title = tr('title');
        for (const el of document.querySelectorAll('[data-i18n]')) el.textContent = tr(el.dataset.i18n);
        for (const el of document.querySelectorAll('[data-i18n-title]')) el.title = tr(el.dataset.i18nTitle);
        for (const el of document.querySelectorAll('[data-i18n-placeholder]')) el.placeholder = tr(el.dataset.i18nPlaceholder);
        for (const el of document.querySelectorAll('[data-i18n-aria]')) el.setAttribute('aria-label', tr(el.dataset.i18nAria));
        for (const el of document.querySelectorAll('[data-lang]')) {
            el.classList.toggle('active', el.dataset.lang === lang);
            el.setAttribute('aria-pressed', String(el.dataset.lang === lang));
        }
        updateNLabel();
    }

    function setLang(l, { save = true } = {}) {
        if (!I18N[l]) return;
        lang = l;
        if (save) {
            try { localStorage.setItem('site-lang', l); } catch { /* storage unavailable */ }
        }
        applyStaticText();
        renderStatus();
        renderOutput();
        renderDmin();
        if (app.code) writeHash();
        if (app.hover) tooltip.hidden = true;
        if (exp.dialog.open) updateExport();
    }

    // The site-wide saved choice wins; a shared link's language (hashLang) is
    // only used by visitors who never picked one; then the browser language.
    function initialLang(hashLang) {
        try {
            const saved = localStorage.getItem('site-lang');
            if (I18N[saved]) return saved;
        } catch { /* storage unavailable */ }
        if (I18N[hashLang]) return hashLang;
        return (navigator.language || '').toLowerCase().startsWith('fr') ? 'fr' : 'en';
    }

    for (const btn of document.querySelectorAll('[data-lang]')) {
        btn.addEventListener('click', () => setLang(btn.dataset.lang));
    }

    // ===== Light / dark theme =====
    // 'auto' follows the system; 'light' / 'dark' set data-theme on <html>,
    // which style.css uses to override prefers-color-scheme. The inline script
    // in index.html applies the saved choice before the first paint.
    const THEMES = ['auto', 'light', 'dark'];

    function setTheme(t, { save = true } = {}) {
        const theme = THEMES.includes(t) ? t : 'auto';
        const root = document.documentElement;
        if (theme === 'auto') delete root.dataset.theme;
        else root.dataset.theme = theme;
        if (save) {
            try { localStorage.setItem('site-theme', theme); } catch { /* storage unavailable */ }
        }
        for (const el of document.querySelectorAll('[data-theme-choice]')) {
            el.classList.toggle('active', el.dataset.themeChoice === theme);
            el.setAttribute('aria-pressed', String(el.dataset.themeChoice === theme));
        }
        readTheme();    // the canvas takes its colours from the CSS variables
        draw();
    }

    function savedTheme() {
        try { return localStorage.getItem('site-theme') || 'auto'; } catch { return 'auto'; }
    }

    for (const btn of document.querySelectorAll('[data-theme-choice]')) {
        btn.addEventListener('click', () => setTheme(btn.dataset.themeChoice));
    }

    // Another page of the site changed a setting in another tab: follow it.
    window.addEventListener('storage', e => {
        if (e.key === 'site-theme') setTheme(e.newValue || 'auto', { save: false });
        if (e.key === 'site-lang' && I18N[e.newValue] && e.newValue !== lang) setLang(e.newValue, { save: false });
    });

    // ===== URL hash (shareable state) =====
    function writeHash() {
        const h = `g=${app.code.tokens.join(',')}&enc=${app.code.rec ? 'rsc' : 'ff'}&term=${app.term}`
            + `&n=${app.N}&m=${app.u.join('')}&lang=${lang}`;
        history.replaceState(null, '', `#${h}`);
    }

    function setRadio(name, value) {
        const el = document.querySelector(`input[name="${name}"][value="${value}"]`);
        if (el) el.checked = true;
    }

    function readHash() {
        const p = new URLSearchParams(location.hash.slice(1));
        if (p.has('g')) gensIn.value = p.get('g').replace(/,/g, ' ');
        if (p.has('n')) nIn.value = p.get('n');
        if (p.has('m')) msgIn.value = p.get('m');
        if (p.has('enc')) setRadio('enc', p.get('enc'));
        if (p.has('term')) setRadio('term', p.get('term'));
        return p.get('lang');
    }

    // ===== Canvas interaction =====
    const pointers = new Map();
    let drag = null, pinch = null;

    const localPos = e => {
        const r = canvas.getBoundingClientRect();
        return { x: e.clientX - r.left, y: e.clientY - r.top };
    };

    function startPinch() {
        const [a, b] = [...pointers.values()];
        const cx = (a.x + b.x) / 2, cy = (a.y + b.y) / 2;
        pinch = {
            d: Math.hypot(a.x - b.x, a.y - b.y) || 1,
            kx: view.kx,
            ky: view.ky,
            wx: (cx - view.ox) / view.kx,
            wy: (cy - view.oy) / view.ky,
        };
    }

    canvas.addEventListener('pointerdown', e => {
        if (e.pointerType === 'mouse' && e.button !== 0) return;
        canvas.setPointerCapture(e.pointerId);
        const p = localPos(e);
        pointers.set(e.pointerId, p);
        if (pointers.size === 1) {
            drag = { x: p.x, y: p.y, ox: view.ox, oy: view.oy, moved: false, hit: hitTest(p.x, p.y) };
        } else if (pointers.size === 2) {
            drag = null;
            startPinch();
        }
    });

    canvas.addEventListener('pointermove', e => {
        const p = localPos(e);
        if (!pointers.has(e.pointerId)) { hover(p); return; }
        pointers.set(e.pointerId, p);

        if (pinch && pointers.size >= 2) {
            const [a, b] = [...pointers.values()];
            const cx = (a.x + b.x) / 2, cy = (a.y + b.y) / 2;
            const f = Math.hypot(a.x - b.x, a.y - b.y) / pinch.d;
            view.kx = clamp(pinch.kx * f, view.minKx, MAX_ZOOM);
            view.ky = clamp(pinch.ky * f, view.minKy, MAX_ZOOM);
            view.ox = cx - pinch.wx * view.kx;
            view.oy = cy - pinch.wy * view.ky;
            draw();
        } else if (drag) {
            const dx = p.x - drag.x, dy = p.y - drag.y;
            if (!drag.moved && Math.hypot(dx, dy) > 4) {
                drag.moved = true;
                canvas.classList.add('dragging');
                tooltip.hidden = true;
            }
            if (drag.moved) {
                view.ox = drag.ox + dx;
                view.oy = drag.oy + dy;
                draw();
            }
        }
    });

    function endPointer(e) {
        if (!pointers.has(e.pointerId)) return;
        const p = localPos(e);
        const d = drag;
        pointers.delete(e.pointerId);

        if (e.type === 'pointerup' && d && !d.moved && d.hit && pointers.size === 0) {
            const hit = hitTest(p.x, p.y);
            if (hit && hit.t === d.hit.t && hit.s === d.hit.s) {
                clickNode(hit.t, hit.s);
                app.hover = null;
                hover(p);
            }
        }

        if (pointers.size === 0) {
            drag = null;
            pinch = null;
            canvas.classList.remove('dragging');
        } else if (pointers.size === 1) {
            // pinch ended with one finger still down: continue as a pan
            pinch = null;
            const [q] = [...pointers.values()];
            drag = { x: q.x, y: q.y, ox: view.ox, oy: view.oy, moved: true, hit: null };
        }
    }
    canvas.addEventListener('pointerup', endPointer);
    canvas.addEventListener('pointercancel', endPointer);
    canvas.addEventListener('pointerleave', () => { if (pointers.size === 0) hover(null); });

    // Wheel: both axes by default; horizontal only with Shift or over the time
    // axis; vertical only with Alt or over the state axis. (Browsers turn
    // Shift+wheel into a horizontal delta, hence `dy || dx`.)
    canvas.addEventListener('wheel', e => {
        e.preventDefault();
        const p = localPos(e);
        const unit = e.deltaMode === 1 ? 16 : e.deltaMode === 2 ? view.H : 1;
        const dx = e.deltaX * unit, dy = e.deltaY * unit;
        const axis = overAxis(p);
        const f = Math.exp(-(dy || dx) * WHEEL_SPEED);

        if (e.shiftKey || axis === 'x') {
            zoomAt(p.x, p.y, f, 1);
        } else if (e.altKey || axis === 'y') {
            zoomAt(p.x, p.y, 1, f);
        } else if (!e.ctrlKey && Math.abs(dx) > Math.abs(dy)) {
            // horizontal trackpad swipe: pan
            view.ox -= dx;
            draw();
        } else {
            zoomAt(p.x, p.y, f, f);
        }
        hover(p);
    }, { passive: false });

    for (const btn of document.querySelectorAll('[data-zoom]')) {
        btn.addEventListener('click', () => {
            const f = btn.dataset.dir === 'in' ? 1.4 : 1 / 1.4;
            const axis = btn.dataset.zoom;
            const cx = gutter + (view.W - gutter) / 2;
            const cy = TOP + (view.H - TOP) / 2;
            zoomAt(cx, cy, axis === 'y' ? 1 : f, axis === 'x' ? 1 : f);
        });
    }
    $('fit').addEventListener('click', () => { fitView(); draw(); });
    showPrevEl.addEventListener('click', () => {
        showPrev = !showPrev;
        showPrevEl.setAttribute('aria-pressed', String(showPrev));
        draw();
    });

    // ===== Form events =====
    form.addEventListener('submit', e => { e.preventDefault(); applyInputs({ refit: true }); });
    gensIn.addEventListener('change', () => applyInputs());
    nIn.addEventListener('input', () => applyInputs());
    msgIn.addEventListener('input', () => applyInputs());
    for (const el of document.querySelectorAll('input[name="term"], input[name="enc"]')) {
        el.addEventListener('change', () => applyInputs({ refit: true }));
    }
    $('random').addEventListener('click', () => {
        const N = clamp(Number(nIn.value) || 8, 1, MAX_N);
        msgIn.value = Array.from({ length: N }, () => (Math.random() < 0.5 ? 0 : 1)).join('');
        applyInputs();
    });

    // ===== Init =====
    setTheme(savedTheme(), { save: false });
    window.matchMedia('(prefers-color-scheme: dark)').addEventListener('change', () => { readTheme(); draw(); });
    const hashLang = readHash();
    lang = initialLang(hashLang);
    applyStaticText();
    sizeCanvas();
    applyInputs({ refit: true });

    new ResizeObserver(() => {
        sizeCanvas();
        if (view.needsFit) fitView();
        draw();
    }).observe(wrap);
})();
