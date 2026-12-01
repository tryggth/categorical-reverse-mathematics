#!/usr/bin/env python3
"""Deterministic build-time data extractor for the CRM-Reader (Spec 07, Phase 1).

Read-only on the frozen monograph sources (docs/*.tex, docs/technical_claims_foundations.md,
blueprint/lean_decls, HomotopyCRM/*.lean). Emits static JSON bundles into
home_page/reader/data/ :

  version.json, asset_manifest.json, katex_macros.json, lean_links.json, claims_index.json,
  glossary_touchstones.json, reader_sections.json, mcq_bank_phase1.json

Usage:  python3 scripts/build_reader_bundle.py [--out-data DIR]
Exit status is non-zero on any extraction failure or any build warning.
"""
from __future__ import annotations

import argparse
import bisect
import datetime
import hashlib
import html
import json
import pathlib
import re
import subprocess
import sys
import unicodedata

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
READER = ROOT / "home_page" / "reader"
MAIN_TEX = DOCS / "categorical_reverse_mathematics.tex"
CH00_TEX = DOCS / "ch00_invitation_russells_socks.tex"
CH07_TEX = DOCS / "ch07_sets_residuum.tex"
CLAIMS_MD = DOCS / "technical_claims_foundations.md"
LEAN_DECLS = ROOT / "blueprint" / "lean_decls"
LEAN_DIR = ROOT / "HomotopyCRM"
BANK_SRC = ROOT / "scripts" / "reader_content" / "mcq_bank_phase1.src"

READER_VERSION = "0.1.0-alpha"
MONOGRAPH_TAG = "v2.3"
REPO_URL = "https://github.com/tryggth/categorical-reverse-mathematics"

# --------------------------------------------------------------------------------------
# Touchstone registry (authored by the Opus orchestrator; embedded verbatim)
# --------------------------------------------------------------------------------------
TOUCHSTONES = [
 {"id":"TS_T_ODD","kind":"anchor","name_tex":r"$\mathcal{T}_{\mathrm{odd}}$ in $\mathbf{Nom}$","axes":["I","II"],"lean_module":"HomotopyCRM/NominalSimplicity.lean",
  "keywords":["Nom","nominal","T_{\\mathrm{odd}}","odd-finset","parity torsor","EvenFinset","Sym(\\mathbb{N})","atom"],
  "behavior":{"I":r"$\Gamma(\mathcal{T}_{\mathrm{odd}}) = \emptyset$; $[\mathcal{T}_{\mathrm{odd}}] = \partial(1) \neq 0 \in H^1(\mathbf{Nom}; \mathrm{EvenFinset})$; $\mathbf{Nom} \not\models \mathrm{IAC}, \mathrm{AC}_\omega, \mathrm{Proj}_1$; splits once one atom is named",
              "II":r"$\mathbf{Nom}$ is Boolean and two-valued ($\models \mathrm{LEM}$)",
              "III":r"$\Delta(\mathbb{N})$ is an $\mathrm{NNO}$, yet $\mathrm{Res}_{\mathrm{Ded}}(\mathbb{A}) = \emptyset$ (Dedekind-finite atoms)","IV":"—","V":"—"},
  "notes":[r"Scotoma: $H^1(\mathbf{Nom}; \Delta(\mathbb{Z}/2\mathbb{Z})) = 0$ is blind; equivariant $\mathrm{EvenFinset}$-torsor detection is the Aperture."]},
 {"id":"TS_R2","kind":"anchor","name_tex":r"$R_2 = \mathbb{Z}[\eta]/(2\eta,\eta^2)$ and $\texttt{DualInt} = \mathbb{Z}[\varepsilon]/(\varepsilon^2)$","axes":["IV"],"lean_module":"HomotopyCRM/DeltaRingPerfection.lean",
  "keywords":["R_2","\\delta","Frobenius","DualInt","Nygaard","torsion","\\eta","perfection"],
  "behavior":{"I":"—","II":"—","III":"—",
              "IV":r"Two $\delta$-lifts $\delta_0(\eta)=0$, $\delta_1(\eta)=\eta$ over $\phi(a+b\eta)=a$; $\pi_0\,\mathrm{hofib}_{(R,\phi)}(U^{\simeq})$ is a $\mathrm{Der}_\phi$-pseudo-torsor; $R_2 \cong \mathbb{Z} \oplus \mathbb{F}_2$ additively only; $\texttt{DualInt}$ witnesses Nygaard collapse under $A \to A_{\mathrm{perf}}$","V":"—"},
  "notes":[r"Never $\phi = \mathrm{id}$: $\phi(\eta) = \eta^2 + 2\delta(\eta) = 0$."]},
 {"id":"TS_STEP_Q","kind":"anchor","name_tex":r"Step-product $\mathcal{Q} \subset \prod_{k \ge 1} \mathcal{A}_k$ on $\{0,1\}$","axes":["III","V"],"lean_module":"HomotopyCRM/StepProductPhantom.lean",
  "keywords":["step-product","step product","\\mathcal{A}_k","M_{k+1}","Postnikov","RL(","\\mathcal{Q}","Cat^"],
  "behavior":{"I":"—","II":"—",
              "III":r"Mode (ii) tower phantom: prefixes $e^{(m)}$ replace $\bigoplus$ in the tail quotient, giving $X_\bullet \in RL(\mathcal{Q}) \setminus \mathcal{Q}$","IV":"—",
              "V":r"$\mathcal{A}_k = \mathcal{M}_{k+1}$: $\mathrm{Hom}(1_k,1_k) = \mathcal{M}_k \not\simeq *$, other homs contractible; $\mathrm{Hom}_{\mathcal{Q}}(e^{(m)}, e^{(r)})$ of rank $\min(m,r)$; separates $\mathrm{Cat}^\omega_{(\infty,\infty)}$ from $\mathrm{Cat}^L_{(\infty,\infty)}$"},
  "notes":[]},
 {"id":"TS_F3","kind":"anchor","name_tex":r"$F_3 = \partial\Delta^2$ and $F_n$","axes":["V"],"lean_module":"HomotopyCRM/CubicalAmalgamation.lean",
  "keywords":["F_3","\\partial\\Delta","amalgamation","facet","directed cycle","flow-convex","acyclic"],
  "behavior":{"I":"—","II":"—","III":"—","IV":"—",
              "V":r"Binary ($n=2$) gluing along flow-convex overlaps preserves acyclicity; cubical $n$-amalgamation fails for $n \ge 3$ by closing a directed cycle around $\partial\Delta^2$"},
  "notes":["Also calibrates site geometry (directed combinatorial complexes)."]},
 {"id":"TS_QE0","kind":"anchor","name_tex":r"$\mathcal{Q}_{E_0} = 2^{\mathbb{N}}/E_0$ and $\mathrm{UHF}(2^\infty)$","axes":["I","III","V"],"lean_module":"HomotopyCRM/BorelTailResiduum.lean",
  "keywords":["E_0","UHF","Cantor","tail quotient","condensed","Hamel","Vitali","\\prod_{\\mathbb{N}}"],
  "behavior":{"I":r"Discontinuous $\mathsf{ZFC}$ Hamel splitting ($\mathbb{F}_2^{(\mathfrak{c})}$) vs. non-split condensed class $[q] \neq 0 \in \mathrm{Ext}^1_{\mathbf{CondAb}_{\mathrm{light}}}(\mathcal{Q}_{E_0}, \underline{\mathbb{F}_2^{<\omega}})$",
              "II":"—","III":r"Tail quotient $\prod_{\mathbb{N}} \mathbb{F}_2 / \bigoplus_{\mathbb{N}} \mathbb{F}_2 = \mathrm{Res}_{\mathrm{tail}}(\mathbb{N}, \mathbb{F}_2)$","IV":"—",
              "V":r"Connes modulus $C^*(\mathcal{G}_{E_0}) \cong \mathrm{UHF}(2^\infty)$ with $K_0 \cong \mathbb{Z}[\tfrac{1}{2}]$ and $E_0^{\mathrm{even}}$ parity grading"},
  "notes":[r"Scotoma: $\pi_0^{\mathrm{Pol}}(\mathcal{Q}_{E_0}) \cong *$ is blind (Amphoteric Dissolution)."]},
 {"id":"BL_BZ2","kind":"baseline","name_tex":r"$\mathbf{B}(\mathbb{Z}/2\mathbb{Z}) \simeq \mathbf{Set}^{\mathbb{Z}/2\mathbb{Z}}$","axes":["I","II","III"],"lean_module":"HomotopyCRM/DoctrinalFibration.lean",
  "keywords":["\\mathbb{Z}/2\\mathbb{Z}","Set^{\\mathbb{Z}","torsor","FAC_2","IFAC","single-pair","free orbit","bz2"],
  "behavior":{"I":r"$\models \mathrm{IAC}$ (local splitting over $\mathbb{Z}/2\mathbb{Z} \twoheadrightarrow 1$); $\not\models \mathrm{AC}, \mathrm{Proj}_1$ since $\Gamma(\mathbb{Z}/2\mathbb{Z}) = \emptyset$",
              "II":"Boolean and two-valued; not localic","III":r"Has an $\mathrm{NNO}$ ($\Delta\mathbb{N}$)","IV":"—","V":"—"},
  "notes":[r"Classifies $\mathbb{Z}/2\mathbb{Z}$-torsors; Mode (iii) residual isotropy $\mathrm{Aut}(\mathbf{X}) \cong \mathbb{Z}/2\mathbb{Z}$."]},
 {"id":"BL_SHB","kind":"baseline","name_tex":r"$\mathbf{Sh}(B)$, $B$ a complete Boolean algebra","axes":["I","II","III"],"lean_module":None,
  "keywords":["Sh(B)","Boolean algebra","Barr","Diaconescu","Freyd","localic","Sh_{\\mathcal{S}}"],
  "behavior":{"I":r"Over $\mathbf{Set}_{\mathrm{AC}}$: $\models \mathrm{AC}$ (Barr–Diaconescu–Freyd: $\mathcal{E} \models \mathrm{AC} \iff \mathcal{E} \simeq \mathbf{Sh}(B)$)",
              "II":r"Boolean and localic; two-valued only when $B = 2$","III":r"Has an $\mathrm{NNO}$","IV":"—","V":"—"},
  "notes":[r"Base dependence: over $M \models \mathsf{ZF}$, some $\mathbf{Sh}_M(\mathbb{B}) \models \mathrm{AC}$ iff $M \models \mathsf{SVC}$."]},
 {"id":"BL_FINSET","kind":"baseline","name_tex":r"$\mathbf{FinSet}$","axes":["I","II","III"],"lean_module":"HomotopyCRM/InfinityResiduum.lean",
  "keywords":["FinSet","lasso","NNO","pigeonhole","Dedekind","\\mathsf{Inf}","Pro(\\mathbf{FinSet})"],
  "behavior":{"I":"Every epimorphism splits and $1$ is projective: all Choice residua vanish","II":r"Boolean ($\Omega \simeq 1+1$)",
              "III":r"No $\mathrm{NNO}$: lasso phantom $\widehat{\mathbb{N}}_{\mathrm{lasso}} \twoheadrightarrow \widehat{\mathbb{Z}}$ in $\mathrm{Pro}(\mathbf{FinSet})$; $\mathrm{Res}_{\mathrm{Ded}} = \emptyset$ and $\prod/\bigoplus$ trivial ($\neg\mathsf{Inf}$)","IV":"—","V":"—"},
  "notes":[]},
 {"id":"BL_EFF","kind":"baseline","name_tex":r"$\mathcal{E}\mathrm{ff} = \mathbf{RT}(\mathcal{K}_1)$","axes":["I","II","III"],"lean_module":None,
  "keywords":["Eff","\\mathcal{E}\\mathrm{ff}","effective topos","realizability","\\mathbf{LTT}","evanescent","j > \\mathrm{id}"],
  "behavior":{"I":r"$\not\models \mathrm{IAC}$ (Diaconescu, since $\mathrm{LEM}$ fails); arithmetic-base $\mathrm{DC}_{\mathbb{N}}$ holds","II":r"Non-Boolean: $\mathrm{LEM}$ fails",
              "III":r"Has an $\mathrm{NNO}$","IV":"—","V":"—"},
  "notes":[r"Evanescent Residuum: the strict cone $\{j \in \mathbf{LTT}(\mathcal{E}\mathrm{ff}) \mid j > \mathrm{id}_\Omega\}$ has no maximal admissible element."]},
 {"id":"LT_M1","kind":"local","name_tex":r"$M_1 = (\{0,1\}, (0\;1))$","axes":[],"lean_module":None,"keywords":["M_1"],"behavior":{},"notes":[r"Single-pair $T_1$-model; $\mathrm{End} = \{\mathrm{id}, (0\;1)\}$; finite $T_1$-models are $M_k$ with $|\mathrm{Aut}| = 2^k k!$."]},
 {"id":"LT_N1","kind":"local","name_tex":r"$N_1 = (\{0,1\}, \{0\}, [0,0], (0\;1))$","axes":[],"lean_module":None,"keywords":["N_1","pt_{N_1}"],"behavior":{},"notes":[r"Single-pair $T_2$-model; the point $\mathrm{pt}_{N_1}$ refutes global sections of $\mathbf{p}$."]},
 {"id":"LT_N2","kind":"local","name_tex":r"$N_2$ with $\mathrm{Aut}_{T_2}(N_2) \cong D_4$","axes":[],"lean_module":None,"keywords":["N_2","D_4","dihedral","pair swap"],"behavior":{},"notes":[r"Orbits of $D_4$ on $X^n$ ($n \ge 1$) have size $4$ or $8$, so no definable set has exactly $2$ elements."]},
 {"id":"LT_NAIVE","kind":"local","name_tex":r"$N_1^{\mathrm{naive}} \hookrightarrow M_1^{\mathrm{naive}}$","axes":[],"lean_module":None,"keywords":["naive"],"behavior":{},"notes":[r"One-sock retract of the two-sock fiber; $|\mathrm{End}(M_1^{\mathrm{naive}})| = 4$."]},
 {"id":"LT_C3","kind":"local","name_tex":r"$C_3 = (\{0,1,2\}, (0\;1\;2))$","axes":[],"lean_module":None,"keywords":["C_3","C_m","cycle"],"behavior":{},"notes":[r"Omits $\mathrm{inv}$; cycle-period rule $\mathrm{Hom}(C_m, C_n) \neq \emptyset \iff n \mid m$."]},
 {"id":"LT_EQ","kind":"local","name_tex":r"$E_Q = (\emptyset, \{0\}, !, !)$","axes":[],"lean_module":None,"keywords":["E_Q"],"behavior":{},"notes":[r"Omits $\mathrm{inv\_cover}$; a subterminal with empty sock carrier."]},
 {"id":"LT_U3Q","kind":"local","name_tex":r"$U_3^Q = (\{0,1,2\}, \{0\}, [0,0,0], [1,0,1])$","axes":[],"lean_module":None,"keywords":["U_3"],"behavior":{},"notes":[r"Omits $\mathrm{fiber\_le\_2}$; breaks global involution: $s(s(2)) = 0 \neq 2$."]},
 {"id":"LT_ONE","kind":"local","name_tex":r"$\mathbf{1}$ (one-element structure)","axes":[],"lean_module":None,"keywords":["\\mathbf{1}"],"behavior":{},"notes":[r"Omits $\mathrm{free}$; terminal exactly when $\mathrm{free} \notin S$."]},
 {"id":"LT_O","kind":"local","name_tex":r"$O_{2r+1,r+1}$","axes":[],"lean_module":None,"keywords":["O_{2r+1"],"behavior":{},"notes":[r"End-rigid family without $\mathrm{inv\_cover}$; rescues the $\mathsf{subterm}$ cells under inhabitedness."]},
 {"id":"LT_R","kind":"local","name_tex":r"$R_\ell$ ($\ell$ an odd prime)","axes":[],"lean_module":None,"keywords":["R_\\ell"],"behavior":{},"notes":[r"End-rigid models of $\{\mathrm{inv\_cover}, \mathrm{free}\}$."]},
 {"id":"LT_W2","kind":"local","name_tex":r"$W_2 = (\{0,1\}, \{0\}, [0,0], [0,0])$","axes":[],"lean_module":None,"keywords":["W_2"],"behavior":{},"notes":["Connected, with a non-invertible constant endomorphism."]},
 {"id":"LT_H","kind":"local","name_tex":r"$H_5$ vs. $H_7$","axes":[],"lean_module":None,"keywords":["H_5","H_7"],"behavior":{},"notes":[r"Hom-orthogonal connected pair over $Q = \{0\}$."]},
 {"id":"LT_M0","kind":"local","name_tex":r"$M_0 = (\emptyset, !)$","axes":[],"lean_module":None,"keywords":["M_0","inhabited"],"behavior":{},"notes":[r"Empty model; omitted by the open subtopos $\mathcal{E}_{\mathrm{inh}}$."]},
]
ANCHORS = ["TS_T_ODD","TS_R2","TS_STEP_Q","TS_F3","TS_QE0"]; BASELINES = ["BL_BZ2","BL_SHB","BL_FINSET","BL_EFF"]
ENV_TOUCHSTONES = {
 "inv:thm:main":["LT_N2","LT_M1","LT_N1"], "inv:def:T1":["LT_M1","LT_C3","LT_ONE"], "inv:prop:retract-trap":["LT_NAIVE","LT_M1"],
 "inv:def:T2":["LT_N1","LT_EQ","LT_U3Q","LT_ONE"], "inv:prop:irredundancy":["LT_C3","LT_ONE","LT_EQ","LT_U3Q"], "inv:lem:coproducts-connected":["LT_M0"],
 "inv:lem:five-sieves":["LT_O","LT_R","LT_W2","LT_H","LT_U3Q"], "inv:thm:thirty-one-misses":["LT_O","LT_R","LT_W2","LT_H"], "inv:rem:inhabited":["LT_M0","LT_EQ","LT_O"],
 "inv:lem:coherent-deduction":["LT_U3Q","LT_ONE"], "inv:thm:summit-morita":["LT_M1","LT_N1","LT_N2"], "inv:prop:explicit-bi-interp":["LT_M0","LT_N2"],
 "inv:thm:non-bi-interp":["LT_N2"], "inv:fig:d4-model":["LT_N2"], "inv:sec:crm":["BL_BZ2","TS_T_ODD","LT_N1","LT_M0"],
 "def:comparison-triple":["BL_BZ2"], "def:residuum":["BL_BZ2","BL_SHB"], "prop:tri-modal-factorization":["BL_BZ2","TS_T_ODD","BL_FINSET","TS_STEP_Q","TS_R2"],
 "rem:framed-equipments":["BL_BZ2"], "rem:anchor-witnesses":ANCHORS, "def:doctrinal-philosophy":["TS_T_ODD","TS_QE0","BL_EFF"],
 "prop:anti-casuistry-schism":["BL_BZ2","BL_SHB"], "sec:finset-infinity":["BL_FINSET","TS_T_ODD","TS_QE0","TS_STEP_Q"],
 "tab:five-axis-master":ANCHORS+BASELINES, "prin:conservation":["BL_SHB","BL_FINSET"],
}
# Section/alias identities: the catalog calls Section 1.6 "thm:finset-infinity-residua".
ALIASES = {"thm:finset-infinity-residua": "sec:finset-infinity"}

ENV_KIND = {
    "theorem": "Theorem", "proposition": "Proposition", "lemma": "Lemma", "conjecture": "Conjecture",
    "principle": "Principle", "definition": "Definition", "remark": "Remark", "remarkx": "Remark",
    "problem": "Problem",
    "invtheorem": "Theorem", "invproposition": "Proposition", "invlemma": "Lemma",
    "invdefinition": "Definition", "invremark": "Remark",
}
ENV_NAMES_RE = "|".join(sorted(ENV_KIND, key=len, reverse=True))


# --------------------------------------------------------------------------------------
# Generic helpers
# --------------------------------------------------------------------------------------
class BuildError(Exception):
    pass


def jdump(path: pathlib.Path, obj, indent=None) -> None:
    if indent is None:
        s = json.dumps(obj, ensure_ascii=False, separators=(",", ":"))
    else:
        s = json.dumps(obj, ensure_ascii=False, indent=indent)
    path.write_text(s + "\n", encoding="utf-8")


def anchor_of(label: str) -> str:
    return re.sub(r"[^A-Za-z0-9]+", "-", label).strip("-")


def strip_comments(text: str) -> str:
    """Remove unescaped % comments, preserving line count. Comment-only lines become U+0001."""
    out = []
    for line in text.split("\n"):
        cut = None
        i = 0
        while i < len(line):
            c = line[i]
            if c == "\\":
                i += 2
                continue
            if c == "%":
                cut = i
                break
            i += 1
        if cut is None:
            out.append(line)
        else:
            rest = line[:cut]
            out.append(rest if rest.strip() else "\u0001")
    return "\n".join(out)


def match_brace(s: str, i: int) -> int:
    """s[i] == '{'. Return index of the matching '}' (escapes skipped)."""
    depth = 0
    n = len(s)
    j = i
    while j < n:
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return j
        j += 1
    raise BuildError("unbalanced brace at offset %d: %r" % (i, s[i:i + 60]))


def skip_ws(s: str, i: int) -> int:
    while i < len(s) and s[i] in " \t\n\u0001":
        i += 1
    return i


def read_group(s: str, i: int):
    k = skip_ws(s, i)
    if k >= len(s) or s[k] != "{":
        return None, i
    j = match_brace(s, k)
    return s[k + 1:j], j + 1


def read_opt(s: str, i: int):
    k = skip_ws(s, i)
    if k < len(s) and s[k] == "[":
        dbr = 0
        dcb = 0
        j = k
        while j < len(s):
            c = s[j]
            if c == "\\":
                j += 2
                continue
            if c == "{":
                dcb += 1
            elif c == "}":
                dcb -= 1
            elif c == "[" and dcb == 0:
                dbr += 1
            elif c == "]" and dcb == 0:
                dbr -= 1
                if dbr == 0:
                    return s[k + 1:j], j + 1
            j += 1
        raise BuildError("unbalanced [ at %r" % s[k:k + 60])
    return None, i


def find_env_end(s: str, name: str, start: int):
    """Find matching \\end{name} for a \\begin{name} whose body begins at `start` (after the begin)."""
    pat = re.compile(r"\\(begin|end)\{" + re.escape(name) + r"\}")
    depth = 1
    for m in pat.finditer(s, start):
        if m.group(1) == "begin":
            depth += 1
        else:
            depth -= 1
            if depth == 0:
                return m.start(), m.end()
    raise BuildError("missing \\end{%s}" % name)


def split_top(s: str, sep: str):
    """Split on `sep` ('&' or '\\\\') at brace depth 0 and outside nested tabular environments."""
    parts = []
    cur = []
    depth = 0
    env = 0
    i = 0
    n = len(s)
    while i < n:
        c = s[i]
        if c == "\\":
            if s.startswith("\\begin{tabular", i):
                env += 1
            elif s.startswith("\\end{tabular", i):
                env -= 1
            if sep == "\\\\" and s.startswith("\\\\", i):
                if depth == 0 and env == 0:
                    parts.append("".join(cur))
                    cur = []
                    i += 2
                    # optional [..] spacing
                    m = re.match(r"\s*\[\s*[-0-9.]+\s*[a-z]{2}\s*\]", s[i:])
                    if m:
                        i += m.end()
                    continue
                cur.append("\\\\")
                i += 2
                continue
            if sep == "&" and s.startswith("\\&", i):
                cur.append("\\&")
                i += 2
                continue
            cur.append(s[i:i + 2])
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
        if sep == "&" and c == "&" and depth == 0 and env == 0:
            parts.append("".join(cur))
            cur = []
            i += 1
            continue
        cur.append(c)
        i += 1
    parts.append("".join(cur))
    return parts


def roman(n: int, upper=False) -> str:
    vals = [(10, "x"), (9, "ix"), (5, "v"), (4, "iv"), (1, "i")]
    out = ""
    for v, r in vals:
        while n >= v:
            out += r
            n -= v
    return out.upper() if upper else out


def alpha(n: int) -> str:
    return chr(ord("a") + n - 1)


# --------------------------------------------------------------------------------------
# Inline TeX -> HTML converter
# --------------------------------------------------------------------------------------
ACCENTS = {"'": "\u0301", "`": "\u0300", '"': "\u0308", "^": "\u0302", "~": "\u0303", "=": "\u0304",
           ".": "\u0307", "v": "\u030C", "c": "\u0327", "u": "\u0306", "H": "\u030B", "k": "\u0328"}
DROP0 = {"footnotesize", "scriptsize", "small", "tiny", "large", "Large", "normalsize", "allowbreak",
         "noindent", "medskip", "smallskip", "bigskip", "phantomsection", "protect", "qedhere", "centering",
         "relax", "ignorespaces", "hfill", "par", "leanwitness", "leanok", "mathlibok", "notready",
         "raggedright", "sloppy", "itshape", "bfseries", "normalfont", "upshape", "mdseries", "rmfamily",
         "sffamily", "ttfamily", "clearpage", "newpage", "nobreak", "nopagebreak", "strut", "mathstrut",
         "sloppy", "unskip"}
WRAP_PLAIN = {"textsf", "textup", "mbox", "textrm", "textnormal", "textsc", "text", "uppercase", "MakeUppercase",
              "underline", "textmd"}
SYMBOLS = {"S": "§", "P": "¶", "ldots": "…", "dots": "…", "textellipsis": "…", "quad": "&emsp;",
           "qquad": "&emsp;&emsp;", "enspace": "&ensp;", "textbackslash": "&#92;", "textasciitilde": "~",
           "textasciicircum": "^", "textunderscore": "_", "textbar": "|", "textless": "&lt;",
           "textgreater": "&gt;", "textendash": "–", "textemdash": "—", "dag": "†", "ddag": "‡",
           "copyright": "©", "ss": "ß", "o": "ø", "O": "Ø", "ae": "æ", "AE": "Æ", "oe": "œ", "aa": "å",
           "l": "ł", "L": "Ł", "i": "ı", "j": "ȷ", "TeX": "TeX", "LaTeX": "LaTeX", "lq": "‘", "rq": "’"}


class Inline:
    """Converts LaTeX text (with $..$ math) into HTML; math is kept as $..$ for KaTeX."""

    def __init__(self, labels: dict, warnings: list):
        self.labels = labels
        self.warnings = warnings
        self.unresolved: list = []
        self.where = ""

    # ---- math ----
    def math(self, m: str) -> str:
        m = re.sub(r"\\label\{[^}]*\}", "", m)
        m = re.sub(r"\\index\{[^}]*\}", "", m)
        m = re.sub(r"\\(qedhere|allowbreak)(?![A-Za-z])", "", m)
        m = m.replace("\u0001", "")
        return html.escape(m, quote=False)

    @staticmethod
    def find_dollar(s: str, i: int) -> int:
        j = i
        n = len(s)
        while j < n:
            c = s[j]
            if c == "\\":
                j += 2
                continue
            if c == "$":
                return j
            j += 1
        return -1

    def warn(self, msg: str) -> None:
        self.warnings.append("%s: %s" % (self.where, msg))

    # ---- text ----
    def html(self, s: str, where: str = "") -> str:
        if where:
            self.where = where
        return self.conv(s)

    def conv(self, s: str) -> str:
        out = []
        i = 0
        n = len(s)
        while i < n:
            c = s[i]
            if c == "\u0001":
                i += 1
                continue
            if c == "$":
                j = self.find_dollar(s, i + 1)
                if j < 0:
                    self.warn("unbalanced $ in %r" % s[i:i + 50])
                    i += 1
                    continue
                out.append("$" + self.math(s[i + 1:j]) + "$")
                i = j + 1
                continue
            if c == "\\":
                i = self.command(s, i, out)
                continue
            if c == "{":
                j = match_brace(s, i)
                out.append(self.conv(s[i + 1:j]))
                i = j + 1
                continue
            if c == "}":
                i += 1
                continue
            if c == "~":
                out.append("&nbsp;")
                i += 1
                continue
            if c == "-":
                if s.startswith("---", i):
                    out.append("—")
                    i += 3
                elif s.startswith("--", i):
                    out.append("–")
                    i += 2
                else:
                    out.append("-")
                    i += 1
                continue
            if c == "`":
                if s.startswith("``", i):
                    out.append("“")
                    i += 2
                else:
                    out.append("‘")
                    i += 1
                continue
            if c == "'":
                if s.startswith("''", i):
                    out.append("”")
                    i += 2
                else:
                    out.append("’")
                    i += 1
                continue
            if c == "<":
                out.append("&lt;")
            elif c == ">":
                out.append("&gt;")
            elif c == "&":
                out.append("&amp;")
            else:
                out.append(c)
            i += 1
        return "".join(out)

    def accent(self, kind: str, s: str, i: int, out: list) -> int:
        """Apply accent `kind` to the letter/group at s[i:]; return new index."""
        k = skip_ws(s, i) if kind.isalpha() else i
        if k < len(s) and s[k] == "{":
            j = match_brace(s, k)
            base = self.conv(s[k + 1:j])
            nxt = j + 1
        elif k < len(s):
            base = s[k]
            nxt = k + 1
            if base == "\\":
                m = re.match(r"\\([ij])(?![A-Za-z])", s[k:])
                if m:
                    base = m.group(1)
                    nxt = k + m.end()
        else:
            return i
        if base in ("i", "j") and kind in ACCENTS:
            pass
        if len(base) >= 1 and ACCENTS.get(kind):
            out.append(unicodedata.normalize("NFC", base[0] + ACCENTS[kind]) + base[1:])
        else:
            out.append(base)
        return nxt

    def command(self, s: str, i: int, out: list) -> int:
        n = len(s)
        if i + 1 >= n:
            return i + 1
        nxt = s[i + 1]
        if not nxt.isalpha():
            if nxt in "&%_#{}$":
                out.append(html.escape(nxt, quote=False))
                return i + 2
            if nxt == "\\":
                out.append("<br>")
                j = i + 2
                m = re.match(r"\s*\[\s*[-0-9.]+\s*[a-z]{2}\s*\]", s[j:])
                return j + (m.end() if m else 0)
            if nxt == ",":
                out.append("&#8201;")
                return i + 2
            if nxt in ";:!":
                out.append("&nbsp;" if nxt != "!" else "")
                return i + 2
            if nxt == " ":
                out.append(" ")
                return i + 2
            if nxt in "-/@":
                return i + 2
            if nxt in ACCENTS:
                return self.accent(nxt, s, i + 2, out)
            if nxt == "[":
                self.warn("stray \\[ in inline text %r" % s[i:i + 40])
                return i + 2
            self.warn("unknown control symbol \\%s" % nxt)
            return i + 2
        m = re.compile(r"\\([A-Za-z]+)(\*?)").match(s, i)
        name = m.group(1)
        j = m.end()
        if name in ACCENTS and name.isalpha():  # \v \c \u \H \k
            return self.accent(name, s, j, out)
        if name in DROP0:
            return skip_ws(s, j) if True else j
        if name in SYMBOLS:
            out.append(SYMBOLS[name])
            return j
        if name in ("emph", "textit", "textbf", "texttt", "textcolor", "colorbox", "texorpdfstring",
                    "cite", "citep", "ref", "eqref", "index", "label", "hspace", "vspace", "url", "href",
                    "mcell", "footnote", "markboth", "chaptermark", "sectionmark", "color", "pagecolor") \
                or name in WRAP_PLAIN:
            if name in ("emph", "textit"):
                arg, k = read_group(s, j)
                out.append("<em>" + self.conv(arg or "") + "</em>")
                return k
            if name == "textbf":
                arg, k = read_group(s, j)
                out.append("<strong>" + self.conv(arg or "") + "</strong>")
                return k
            if name == "texttt":
                arg, k = read_group(s, j)
                out.append("<code>" + self.conv(arg or "") + "</code>")
                return k
            if name in WRAP_PLAIN:
                arg, k = read_group(s, j)
                out.append(self.conv(arg or ""))
                return k
            if name in ("textcolor", "colorbox"):
                _, k = read_group(s, j)
                arg, k = read_group(s, k)
                out.append(self.conv(arg or ""))
                return k
            if name == "texorpdfstring":
                a, k = read_group(s, j)
                _, k = read_group(s, k)
                out.append(self.conv(a or ""))
                return k
            if name in ("cite", "citep"):
                opt, k = read_opt(s, j)
                keys, k = read_group(s, k)
                keys = (keys or "").replace(" ", "")
                lab = ", ".join(keys.split(","))
                if opt:
                    lab += "; " + self.conv(opt)
                out.append('<span class="cite" data-keys="%s">[%s]</span>' % (html.escape(keys), lab))
                return k
            if name in ("ref", "eqref"):
                lab, k = read_group(s, j)
                out.append(self.ref(lab or ""))
                return k
            if name in ("index", "label", "footnote", "markboth", "chaptermark", "sectionmark", "color",
                        "pagecolor"):
                _, k = read_group(s, j)
                if name == "markboth":
                    _, k = read_group(s, k)
                if name == "footnote":
                    self.warn("footnote dropped")
                return k
            if name in ("hspace", "vspace"):
                _, k = read_group(s, j)
                if name == "hspace":
                    out.append(" ")
                return k
            if name == "url":
                arg, k = read_group(s, j)
                a = html.escape(arg or "")
                out.append('<a href="%s">%s</a>' % (a, a))
                return k
            if name == "href":
                u, k = read_group(s, j)
                t, k = read_group(s, k)
                out.append('<a href="%s">%s</a>' % (html.escape(u or ""), self.conv(t or "")))
                return k
            if name == "mcell":
                a, k = read_group(s, j)
                b, k = read_group(s, k)
                out.append('<span class="mcell"><b>%s</b><br>(%s)</span>' % (self.conv(a or ""), self.conv(b or "")))
                return k
        if name == "begin":
            env, k = read_group(s, j)
            if env in ("tabular", "tabularx"):
                _, k = read_group(s, k)  # column spec
                if env == "tabularx":
                    _, k = read_group(s, k)
                e_start, e_end = find_env_end(s, env, k)
                rows = split_top(s[k:e_start], "\\\\")
                cells = [self.conv(r.strip()) for r in rows if r.strip()]
                out.append("<br>".join(cells))
                return e_end
            self.warn("unsupported inline environment %r" % env)
            return k
        self.warn("unknown command \\%s%s" % (name, m.group(2)))
        return j

    def ref(self, lab: str) -> str:
        lab = lab.strip()
        info = self.labels.get(lab)
        if info is None:
            self.unresolved.append(lab)
            return "<code>%s</code>" % html.escape(lab)
        num = info.get("number") or info.get("display") or lab
        if info.get("in_slice"):
            return '<a class="xref" data-label="%s" href="#/%s/%s">%s</a>' % (
                html.escape(lab), info["module"], info["anchor"], html.escape(str(num)))
        return '<a class="xref ext" data-label="%s" title="%s (outside the Phase 1 slice)">%s</a>' % (
            html.escape(lab), html.escape(str(info.get("display", lab))), html.escape(str(num)))


# --------------------------------------------------------------------------------------
# Phase A: numbering / label scan (mirrors LaTeX counters of the monograph)
# --------------------------------------------------------------------------------------
def tex_plain(t: str) -> str:
    """Crude plain-text rendering of a title (for display names only)."""
    while True:
        k = t.find("\\texorpdfstring")
        if k < 0:
            break
        a, e1 = read_group(t, k + len("\\texorpdfstring"))
        _, e2 = read_group(t, e1)
        t = t[:k] + (a or "") + t[e2:]
    t = re.sub(r"\\[A-Za-z]+\*?", "", t)
    t = re.sub(r"[{}$\\\u0001]", "", t)
    return re.sub(r"\s+", " ", t).strip()


NUM_TOK = re.compile(
    r"\\(?P<sec>chapter|section|subsection)(?P<star>\*?)\s*\{"
    r"|\\begin\{(?P<env>" + ENV_NAMES_RE + r"|table|figure)\}"
    r"|\\caption\s*\{"
    r"|\\label\{(?P<lab>[^}]*)\}"
    r"|\\(?P<mm>mainmatter)(?![A-Za-z])"
)


class Numberer:
    def __init__(self, mode: str):
        self.mode = mode  # "inv" | "main"
        self.mainmatter = mode == "inv"
        self.chapter = 0
        self.section = 0
        self.sub = 0
        self.theorem = 0
        self.problem = 0
        self.table = 0
        self.figure = 0
        self.labels: dict = {}
        self.by_pos: dict = {}
        self.target = None
        self.pending_float = None

    def _ent(self, **kw):
        return kw

    def feed(self, text: str, file_key: str, line_offset: int = 0) -> None:
        text = strip_comments(text)
        starts = [0]
        for m in re.finditer("\n", text):
            starts.append(m.end())

        def line_of(pos):
            return line_offset + bisect.bisect_right(starts, pos)

        inv = self.mode == "inv"
        for m in NUM_TOK.finditer(text):
            line = line_of(m.start())
            if m.group("mm"):
                self.mainmatter = True
                continue
            if m.group("sec"):
                kind = m.group("sec")
                star = bool(m.group("star"))
                b = m.end() - 1
                title = tex_plain(text[b + 1:match_brace(text, b)])
                if kind == "chapter":
                    if inv:
                        ent = dict(kind="chapter", env=None, number=None, display="Invitation", title=title)
                    elif star or not self.mainmatter:
                        ent = dict(kind="chapter*", env=None, number=None, display=title, title=title)
                    else:
                        self.chapter += 1
                        self.section = self.sub = self.theorem = self.problem = self.table = self.figure = 0
                        ent = dict(kind="chapter", env=None, number=str(self.chapter),
                                   display="Chapter %d" % self.chapter, title=title)
                elif kind == "section":
                    if star or not self.mainmatter:
                        ent = dict(kind="section*", env=None, number=None, display=title, title=title)
                    else:
                        self.section += 1
                        self.sub = 0
                        if not inv:  # invtheorem is one global counter in the Invitation
                            self.theorem = 0
                        num = ("I.%d" % self.section) if inv else ("%d.%d" % (self.chapter, self.section))
                        ent = dict(kind="section", env=None, number=num, display="§" + num, title=title)
                else:
                    if star or not self.mainmatter:
                        ent = dict(kind="subsection*", env=None, number=None, display=title, title=title)
                    else:
                        self.sub += 1
                        num = ("I.%d.%d" % (self.section, self.sub)) if inv \
                            else ("%d.%d.%d" % (self.chapter, self.section, self.sub))
                        ent = dict(kind="subsection", env=None, number=num, display="§" + num, title=title)
                ent.update(file=file_key, line=line, label=None)
                self.by_pos[(file_key, line)] = ent
                self.target = ent
                continue
            if m.group("env"):
                env = m.group("env")
                if not self.mainmatter:
                    self.target = None
                    continue
                if env in ("table", "figure"):
                    ent = dict(kind=env, env=env, number=None, display=None, title=None, file=file_key,
                               line=line, label=None)
                    self.by_pos[(file_key, line)] = ent
                    self.pending_float = ent
                    continue
                if env == "problem":
                    self.problem += 1
                    num = "%d.%d" % (self.chapter, self.problem)
                elif inv:
                    self.theorem += 1
                    num = "I.%d" % self.theorem
                else:
                    self.theorem += 1
                    num = "%d.%d.%d" % (self.chapter, self.section, self.theorem)
                kind = ENV_KIND[env]
                ent = dict(kind=kind, env=env, number=num, display="%s %s" % (kind, num), title=None,
                           file=file_key, line=line, label=None)
                self.by_pos[(file_key, line)] = ent
                self.target = ent
                continue
            if m.group(0).startswith("\\caption"):
                ent = self.pending_float
                if ent is None:
                    continue
                if ent["kind"] == "table":
                    self.table += 1
                    c = self.table
                else:
                    self.figure += 1
                    c = self.figure
                num = ("I.%d" % c) if inv else ("%d.%d" % (self.chapter, c))
                ent["number"] = num
                ent["display"] = "%s %s" % ("Table" if ent["kind"] == "table" else "Figure", num)
                self.target = ent
                self.pending_float = None
                continue
            if m.group("lab") is not None:
                lab = m.group("lab").strip()
                if self.target is not None:
                    self.target["label"] = self.target.get("label") or lab
                    self.labels[lab] = self.target
                continue


def scan_numbering():
    inv = Numberer("inv")
    ch00 = CH00_TEX.read_text(encoding="utf-8")
    # The invitation slice starts at \chapter{Invitation ...}
    lines = ch00.split("\n")
    s0 = next(i for i, l in enumerate(lines) if l.startswith("\\chapter{Invitation"))
    e0 = next(i for i, l in enumerate(lines) if l.strip() == "\\endgroup")
    inv.feed("\n".join(lines[s0:e0]), "ch00", s0)

    main = Numberer("main")
    ml = MAIN_TEX.read_text(encoding="utf-8").split("\n")
    i07 = next(i for i, l in enumerate(ml) if "\\IfFileExists{ch07_sets_residuum.tex}" in l)
    main.feed("\n".join(ml[:i07]), "main", 0)
    main.feed(CH07_TEX.read_text(encoding="utf-8"), "ch07", 0)
    main.feed("\n".join(ml[i07 + 1:]), "main", i07 + 1)
    return inv, main


# --------------------------------------------------------------------------------------
# Phase B: block parser for the two reader modules
# --------------------------------------------------------------------------------------
BLANK = re.compile(r"\n[ \t]*\n\s*")
CMD = re.compile(r"\\([A-Za-z]+)(\*?)")
SKIP2 = {"markboth", "addtocontents", "setcounter"}


def label_template(opt):
    if not opt:
        return None
    m = re.search(r"label\s*=\s*", opt)
    if not m:
        return None
    j = m.end()
    depth = 0
    k = j
    while k < len(opt):
        c = opt[k]
        if c == "\\":
            k += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
        elif c == "," and depth == 0:
            break
        k += 1
    return opt[j:k].strip()


def split_items(body: str):
    """Return [(opt_label|None, start, end)] for depth-0 \\item markers."""
    marks = []
    depth = 0
    for m in re.finditer(r"\\(begin|end)\{(?:enumerate|itemize)\}|\\item(?![A-Za-z])", body):
        t = m.group(0)
        if t.startswith("\\begin"):
            depth += 1
        elif t.startswith("\\end"):
            depth -= 1
        elif depth == 0:
            marks.append(m)
    items = []
    for idx, m in enumerate(marks):
        start = m.end()
        end = marks[idx + 1].start() if idx + 1 < len(marks) else len(body)
        opt, k = read_opt(body, start)
        if opt is not None:
            start = k
        items.append((opt, start, end))
    return items


class Parser:
    def __init__(self, file_key, module_id, entities, inl, claims, decks, touchstones_by_id, labels):
        self.file = file_key
        self.module = module_id
        self.entities = entities
        self.inl = inl
        self.claims = claims
        self.decks = decks
        self.ts_ids = [t["id"] for t in TOUCHSTONES]
        self.ts_kw_raw = {t["id"]: list(t["keywords"]) for t in TOUCHSTONES}
        self.labels = labels
        self.warn = inl.warnings

    # ---- attachments ----
    def keys_for(self, label):
        keys = {label}
        if label in ALIASES:
            keys.add(ALIASES[label])
        for a, b in ALIASES.items():
            if b == label:
                keys.add(a)
        return keys

    def attach(self, label, line_start, line_end, raw_tex):
        keys = self.keys_for(label) if label else set()
        cids = []
        for c in self.claims:
            if c["id"] in keys or (c["file"] == self.file and c["line"] is not None
                                   and line_start <= c["line"] <= line_end):
                if c["id"] not in cids:
                    cids.append(c["id"])
        tids = []
        for k in keys:
            for t in ENV_TOUCHSTONES.get(k, []):
                if t not in tids:
                    tids.append(t)
        low = raw_tex.lower()
        for tid in self.ts_ids:
            if tid in tids:
                continue
            for kw in self.ts_kw_raw[tid]:
                # case-insensitive, except very short keywords (<= 4 chars), which are case-sensitive to
                # avoid noise such as "Eff" matching "effective"/"differ".
                if (kw in raw_tex) if len(kw) <= 4 else (kw.lower() in low):
                    tids.append(tid)
                    break
        dids = []
        for d in self.decks:
            if d["target_id"] in keys or any(r in keys for r in d["related_ids"]):
                dids.append(d["id"])
        return cids, tids, dids

    # ---- blocks ----
    def parse_blocks(self, s, base_line, meta, where="") -> list:
        blocks = []
        buf = []
        i = 0
        n = len(s)
        inl = self.inl

        def flush():
            t = "".join(buf).replace("\u0001", "")
            buf.clear()
            if t.strip():
                blocks.append({"type": "p", "html": inl.html(t.strip(), where)})

        while i < n:
            c = s[i]
            if c == "$":
                j = Inline.find_dollar(s, i + 1)
                if j < 0:
                    buf.append(c)
                    i += 1
                    continue
                buf.append(s[i:j + 1])
                i = j + 1
                continue
            if c == "\n":
                m = BLANK.match(s, i)
                if m:
                    flush()
                    i = m.end()
                    continue
                buf.append(c)
                i += 1
                continue
            if c == "\\":
                nx = s[i + 1:i + 2]
                if nx == "[":
                    flush()
                    j = s.index("\\]", i + 2)
                    blocks.append({"type": "math", "tex": s[i + 2:j].replace("\u0001", "").strip()})
                    i = j + 2
                    continue
                if not nx.isalpha():
                    buf.append(s[i:i + 2])
                    i += 2
                    continue
                m = CMD.match(s, i)
                name = m.group(1)
                j = m.end()
                if name == "begin":
                    env, k = read_group(s, j)
                    if env in ENV_KIND:
                        flush()
                        blk, i = self.env_block(env, s, i, k, base_line, where)
                        blocks.append(blk)
                        continue
                    if env in ("enumerate", "itemize"):
                        flush()
                        blk, i = self.list_block(env, s, k, base_line, where)
                        blocks.append(blk)
                        continue
                    if env in ("gather*", "gather"):
                        flush()
                        e_start, e_end = find_env_end(s, env, k)
                        body = s[k:e_start].replace("\u0001", "").strip()
                        blocks.append({"type": "math", "tex": "\\begin{gathered}" + body + "\\end{gathered}"})
                        i = e_end
                        continue
                    if env == "proof":
                        flush()
                        e_start, e_end = find_env_end(s, "proof", k)
                        sub = self.parse_blocks(s[k:e_start], base_line + s.count("\n", 0, k), {}, where + "/proof")
                        blocks.append({"type": "proof", "blocks": sub})
                        i = e_end
                        continue
                    if env in ("figure", "table"):
                        flush()
                        blk, i = self.float_block(env, s, i, k, base_line, where)
                        blocks.append(blk)
                        continue
                    self.warn.append("%s: unsupported environment %r" % (where, env))
                    buf.append(s[i:k])
                    i = k
                    continue
                if name == "paragraph":
                    flush()
                    arg, k = read_group(s, j)
                    blocks.append({"type": "h4", "html": inl.html(arg or "", where)})
                    i = k
                    continue
                if name == "lean":
                    arg, k = read_group(s, j)
                    meta.setdefault("lean", []).extend([x.strip() for x in (arg or "").split(",") if x.strip()])
                    i = k
                    continue
                if name == "uses":
                    arg, k = read_group(s, j)
                    meta.setdefault("uses", []).extend([x.strip() for x in (arg or "").split(",") if x.strip()])
                    i = k
                    continue
                if name in ("leanwitness", "leanok"):
                    meta[name] = True
                    i = j
                    continue
                if name == "label":
                    arg, k = read_group(s, j)
                    meta.setdefault("label", (arg or "").strip())
                    i = k
                    continue
                if name in ("chapterepigraph", "sectionepigraph"):
                    flush()
                    q, k = read_group(s, j)
                    a, k = read_group(s, k)
                    blocks.append({"type": "epigraph", "quote_html": inl.html(q or "", where),
                                   "attribution_html": inl.html(a or "", where)})
                    i = k
                    continue
                if name in SKIP2:
                    _, k = read_group(s, j)
                    _, k = read_group(s, k)
                    i = k
                    continue
                if name in ("renewcommand", "newcommand"):
                    k = skip_ws(s, j)
                    if s[k:k + 1] == "{":
                        _, k = read_group(s, k)
                    else:
                        mm = re.compile(r"\\[A-Za-z]+").match(s, k)
                        k = mm.end() if mm else k
                    _, k2 = read_opt(s, k)
                    k = k2
                    _, k = read_group(s, k)
                    i = k
                    continue
                if name in ("chaptermark", "sectionmark", "chapter"):
                    _, k = read_group(s, j)
                    i = k
                    continue
                if name == "qedhere":
                    i = j
                    continue
                if name in ("item", "end"):
                    self.warn.append("%s: stray \\%s" % (where, name))
                    i = j
                    continue
                buf.append(s[i:j])
                i = j
                continue
            buf.append(c)
            i += 1
        flush()
        return blocks

    # ---- lists ----
    def list_block(self, env, s, k, base_line, where):
        opt, k2 = read_opt(s, k)
        e_start, e_end = find_env_end(s, env, k2)
        body = s[k2:e_start]
        body_line = base_line + s.count("\n", 0, k2)
        tpl = label_template(opt) if env == "enumerate" else None
        items = []
        for idx, (ol, st, en) in enumerate(split_items(body), 1):
            sub = self.parse_blocks(body[st:en], body_line + body.count("\n", 0, st), {}, where + "/item%d" % idx)
            if ol is not None:
                label = self.inl.html(ol, where)
            elif env == "itemize":
                label = "•"
            else:
                t = tpl if tpl else r"\arabic*."

                def rep(mm):
                    kind = mm.group(1)
                    if kind == "roman":
                        return roman(idx)
                    if kind == "Roman":
                        return roman(idx, True)
                    if kind == "arabic":
                        return str(idx)
                    if kind == "alph":
                        return alpha(idx)
                    return alpha(idx).upper()
                label = self.inl.html(re.sub(r"\\(roman|Roman|arabic|alph|Alph)\*", rep, t), where)
            items.append({"label": label, "blocks": sub})
        return {"type": "list", "ordered": env == "enumerate", "items": items}, e_end

    # ---- theorem-like environments ----
    def env_block(self, name, s, i, k, base_line, where):
        line = base_line + s.count("\n", 0, i)
        e_start, e_end = find_env_end(s, name, k)
        title, k2 = read_opt(s, k)
        body = s[k2:e_start]
        ent = self.entities.get((self.file, line))
        if ent is None:
            raise BuildError("%s: no numbering entity for \\begin{%s} at %s:%d" % (where, name, self.file, line))
        meta: dict = {}
        label = ent.get("label")
        where_e = "%s/%s" % (where, label or ("%s-%s" % (name, ent["number"])))
        blocks = self.parse_blocks(body, base_line + s.count("\n", 0, k2), meta, where_e)
        line_end = base_line + s.count("\n", 0, e_start)
        after = e_end
        proof = None
        mp = re.match(r"[\s\u0001]*\\begin\{proof\}", s[after:])
        if mp:
            pstart = after + mp.end()
            ps, pe = find_env_end(s, "proof", pstart)
            proof = self.parse_blocks(s[pstart:ps], base_line + s.count("\n", 0, pstart), {}, where_e + "/proof")
            after = pe
            line_end = base_line + s.count("\n", 0, ps)
        raw = s[i:after]
        cids, tids, dids = self.attach(label, line, line_end, raw)
        anchor = anchor_of(label) if label else "%s-%s-%s" % (self.module, name, anchor_of(ent["number"]))
        blk = {
            "type": "env", "env": name, "kind": ent["kind"], "number": ent["number"], "display": ent["display"],
            "label": label, "anchor": anchor,
            "title_html": self.inl.html(title, where_e) if title else None,
            "lean_decls": meta.get("lean", []), "uses": meta.get("uses", []),
            "leanwitness": bool(meta.get("leanwitness")), "leanok": bool(meta.get("leanok")),
            "claim_ids": cids, "touchstone_ids": tids, "deck_ids": dids,
            "source": {"file": self.file, "line_start": line, "line_end": line_end},
            "blocks": blocks, "proof": proof,
        }
        return blk, after

    # ---- floats ----
    def float_block(self, env, s, i, k, base_line, where):
        line = base_line + s.count("\n", 0, i)
        e_start, e_end = find_env_end(s, env, k)
        body = s[k:e_start]
        ent = self.entities.get((self.file, line))
        if ent is None or ent.get("number") is None:
            raise BuildError("%s: no numbering entity for %s at %s:%d" % (where, env, self.file, line))
        mcap = re.search(r"\\caption\s*\{", body)
        cap, _ = read_group(body, mcap.end() - 1) if mcap else ("", 0)
        lab = ent.get("label")
        where_f = "%s/%s" % (where, lab or ent["display"])
        line_end = base_line + s.count("\n", 0, e_start)
        cids, tids, dids = self.attach(lab, line, line_end, s[i:e_end])
        common = {"number": ent["number"], "display": ent["display"], "label": lab,
                  "anchor": anchor_of(lab) if lab else "%s-%s-%s" % (self.module, env, anchor_of(ent["number"])),
                  "caption_html": self.inl.html(cap or "", where_f),
                  "claim_ids": cids, "touchstone_ids": tids, "deck_ids": dids,
                  "source": {"file": self.file, "line_start": line, "line_end": line_end}}
        if env == "figure":
            common.update({"type": "figure", "note": "Diagram available in the PDF edition."})
            return common, e_end
        # table
        tb = body
        d = tb.find("\\newcommand{\\mcell}")
        if d >= 0:
            _, k1 = read_group(tb, d + len("\\newcommand"))
            _, k1 = read_opt(tb, k1)
            _, k1 = read_group(tb, k1)
            tb = tb[:d] + tb[k1:]
        mt = re.search(r"\\begin\{(tabularx|tabular)\}", tb)
        tname = mt.group(1)
        _, kk = read_group(tb, mt.end())
        if tname == "tabularx":
            _, kk = read_group(tb, kk)
        t_start, _t_end = find_env_end(tb, tname, kk)
        inner = tb[kk:t_start]
        inner = re.sub(r"\\addlinespace\[[^\]]*\]", "", inner)
        inner = inner.replace("\\toprule", "").replace("\\bottomrule", "")
        pieces = inner.split("\\midrule")

        def rows_of(txt):
            rows = []
            for r in split_top(txt, "\\\\"):
                if not r.replace("\u0001", "").strip():
                    continue
                rows.append([self.inl.html(c.strip(), where_f) for c in split_top(r, "&")])
            return rows
        header = rows_of(pieces[0])
        rows = []
        for p in pieces[1:]:
            rows.extend(rows_of(p))
        common.update({"type": "table", "header": header, "rows": rows})
        return common, e_end


# --------------------------------------------------------------------------------------
# Module assembly (sections, subsections)
# --------------------------------------------------------------------------------------
SEC_TOK = re.compile(r"\\(section|subsection)\s*\{")


def build_module(module_id, title, source_rel, file_key, text, first_line, entities, labels, inl, claims, decks):
    """`text` = raw (not comment-stripped) slice; first_line = 0-based index of its first line."""
    src = strip_comments(text)
    P = Parser(file_key, module_id, entities, inl, claims, decks, None, labels)
    heads = []
    for m in SEC_TOK.finditer(src):
        b = m.end() - 1
        e = match_brace(src, b)
        ttl = src[b + 1:e]
        k = skip_ws(src, e + 1)
        lab = None
        ml = re.compile(r"\\label\{([^}]*)\}").match(src, k)
        body_start = e + 1
        if ml:
            lab = ml.group(1).strip()
            body_start = ml.end()
        heads.append({"level": 1 if m.group(1) == "section" else 2, "title": ttl, "label": lab,
                      "start": m.start(), "body_start": body_start})
    mod = {"id": module_id, "title": title, "source": source_rel, "epigraph": None, "intro_blocks": [],
           "sections": []}
    pre_end = heads[0]["start"] if heads else len(src)
    meta0: dict = {}
    pre = P.parse_blocks(src[:pre_end], first_line + 1, meta0, "%s/intro" % module_id)
    for b in pre:
        if b["type"] == "epigraph" and mod["epigraph"] is None:
            mod["epigraph"] = {"quote_html": b["quote_html"], "attribution_html": b["attribution_html"]}
        else:
            mod["intro_blocks"].append(b)
    for idx, h in enumerate(heads):
        end = heads[idx + 1]["start"] if idx + 1 < len(heads) else len(src)
        line_start = first_line + 1 + src.count("\n", 0, h["start"])
        line_end = first_line + 1 + src.count("\n", 0, end)
        ent = entities.get((file_key, line_start))
        if ent is None or ent.get("number") is None:
            raise BuildError("no numbering entity for section %r at %s:%d" % (h["title"], file_key, line_start))
        meta: dict = {}
        label = h["label"] or ent.get("label")
        where = "%s/%s" % (module_id, label or ent["display"])
        blocks = P.parse_blocks(src[h["body_start"]:end], first_line + 1 + src.count("\n", 0, h["body_start"]),
                                meta, where)
        raw = src[h["start"]:end]
        cids, tids, dids = P.attach(label, line_start, line_end, raw)
        anchor = anchor_of(label) if label else "%s-sec-%s" % (module_id, anchor_of(ent["number"]))
        mod["sections"].append({
            "id": anchor, "label": label, "number": ent["number"], "display": ent["display"],
            "title_html": inl.html(h["title"], where), "level": h["level"],
            "source": {"file": file_key, "line_start": line_start, "line_end": line_end},
            "claim_ids": cids, "touchstone_ids": tids, "deck_ids": dids,
            "lean_decls": meta.get("lean", []), "leanwitness": bool(meta.get("leanwitness")),
            "leanok": bool(meta.get("leanok")), "blocks": blocks,
        })
    return mod


# --------------------------------------------------------------------------------------
# Claims catalog, Lean links, glossary, MCQ bank
# --------------------------------------------------------------------------------------
def md_inline_html(text: str) -> str:
    """Light markdown/TeX -> HTML for catalog cells (math kept as $..$)."""
    out = []
    i = 0
    n = len(text)
    plain = []

    def flush_plain():
        t = "".join(plain)
        plain.clear()
        if not t:
            return
        # code spans first
        pos = 0
        for m in re.finditer(r"`([^`]+)`", t):
            out.append(_md_text(t[pos:m.start()]))
            out.append("<code>%s</code>" % html.escape(m.group(1), quote=False))
            pos = m.end()
        out.append(_md_text(t[pos:]))

    while i < n:
        c = text[i]
        if c == "\\" and i + 1 < n:
            plain.append(text[i:i + 2])
            i += 2
            continue
        if c == "$":
            j = Inline.find_dollar(text, i + 1)
            if j > 0:
                flush_plain()
                out.append("$" + html.escape(text[i + 1:j], quote=False) + "$")
                i = j + 1
                continue
        plain.append(c)
        i += 1
    flush_plain()
    return "".join(out)


def _md_text(t: str) -> str:
    t = html.escape(t, quote=False)
    t = re.sub(r"\*\*([^*]+)\*\*", r"<strong>\1</strong>", t)
    t = t.replace("\\S", "§")
    return t


def parse_claims():
    claims = []
    part = None
    for ln in CLAIMS_MD.read_text(encoding="utf-8").split("\n"):
        if ln.startswith("## 3."):
            part = "I"
        elif ln.startswith("## 4."):
            part = "II"
        elif ln.startswith("## 5."):
            part = "III"
        elif ln.startswith("## 6."):
            part = None
        if not ln.startswith("| `"):
            continue
        cells = [c.strip() for c in ln.strip().strip("|").split("|")]
        if len(cells) != 8 or part is None:
            raise BuildError("malformed claim row: %r (cells=%d)" % (ln[:80], len(cells)))
        cid = cells[0].strip("`")
        loc = cells[2]
        m = re.match(r"^(?:(ch00|ch07):)?(\d+)$", loc)
        if m:
            file_key = m.group(1) or "main"
            line = int(m.group(2))
        else:
            file_key, line = "main", None
        ev = cells[6]
        decls = []
        for d in re.findall(r"HomotopyCRM\.[A-Za-z0-9_.']+", ev):
            d = d.rstrip(".")
            if d not in decls:
                decls.append(d)
        claims.append({
            "id": cid, "part": part, "type": cells[1], "locator": loc, "file": file_key, "line": line,
            "title": cells[3], "axis": cells[4], "grounding": cells[5], "evidence_raw": ev,
            "evidence_html": md_inline_html(ev), "characterization": cells[7], "lean_decls": decls,
        })
    if len(claims) != 264:
        raise BuildError("claims count %d != 264" % len(claims))
    ids = [c["id"] for c in claims]
    if len(set(ids)) != len(ids):
        raise BuildError("duplicate claim ids")
    return claims


DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|instance|inductive)\s+([^\s:({\[]+)")


def build_lean_links():
    decls = [l.strip() for l in LEAN_DECLS.read_text(encoding="utf-8").split("\n") if l.strip()]
    if len(decls) != 152 or len(set(decls)) != 152:
        raise BuildError("blueprint/lean_decls: expected 152 unique declarations, got %d/%d" %
                         (len(decls), len(set(decls))))
    index = {}
    for f in sorted(LEAN_DIR.glob("*.lean")):
        stack = []
        lines = f.read_text(encoding="utf-8").split("\n")
        for i, l in enumerate(lines, 1):
            m = re.match(r"^\s*namespace\s+(\S+)", l)
            if m:
                stack.append(m.group(1))
                continue
            m = re.match(r"^\s*end\s+(\S+)\s*$", l)
            if m and stack and stack[-1] == m.group(1):
                stack.pop()
                continue
            m = DECL_RE.match(l)
            if m:
                nm = m.group(2)
                full = nm[len("_root_."):] if nm.startswith("_root_.") else ".".join(stack + [nm])
                index.setdefault(full, []).append((f, i, m.group(1), lines))
    out = {}
    for d in decls:
        hits = index.get(d, [])
        if len(hits) != 1:
            raise BuildError("lean decl %s resolves to %d locations" % (d, len(hits)))
        f, line, kw, lines = hits[0]
        sig = []
        for k in range(line - 1, min(line - 1 + 6, len(lines))):
            seg = lines[k]
            stop = ":=" in seg or re.search(r"\bwhere\b", seg)
            if ":=" in seg:
                seg = seg[:seg.index(":=")]
            sig.append(seg.rstrip())
            if stop:
                break
        rel = "HomotopyCRM/%s" % f.name
        out[d] = {"module": rel, "line": line, "url": "%s/blob/%s/%s#L%d" % (REPO_URL, MONOGRAPH_TAG, rel, line),
                  "kind": kw, "signature": "\n".join(sig).strip()}
    return {"repo": REPO_URL, "ref": MONOGRAPH_TAG, "count": len(out), "decls": out}


def match_terms_of(sym_raw: str):
    terms = []
    for m in re.finditer(r"\\math(?:rm|bf|sf|cal|bb|frak)\{([^{}]*)\}", sym_raw):
        t = m.group(1).strip()
        if len(t) >= 2:
            terms.append(t)
    plain = re.sub(r"\\[A-Za-z]+", " ", sym_raw)
    plain = re.sub(r"[^A-Za-z]+", " ", plain)
    terms += [w for w in plain.split() if len(w) >= 3]
    seen = []
    for t in terms:
        if t not in seen:
            seen.append(t)
    return seen


def parse_glossary(inl: Inline):
    txt = strip_comments(MAIN_TEX.read_text(encoding="utf-8"))
    a = txt.index("\\chapter{Notation and Symbol Glossary}")
    b = txt.index("\\mainmatter")
    seg = txt[a:b]
    tables = []
    for m in re.finditer(r"\\section\*\{([^}]*)\}", seg):
        title = m.group(1).strip()
        rest = seg[m.end():]
        mt = re.search(r"\\begin\{(xltabular|tabularx)\}", rest)
        name = mt.group(1)
        _, kk = read_group(rest, mt.end())
        _, kk = read_group(rest, kk)
        e_start, _ = find_env_end(rest, name, kk)
        inner = rest[kk:e_start]
        if name == "xltabular":
            body = inner.split("\\endfoot")[-1]
        else:
            body = inner.split("\\midrule", 1)[1].split("\\bottomrule")[0]
        rows = []
        where = "glossary/" + title
        for r in split_top(body, "\\\\"):
            if not r.replace("\u0001", "").strip():
                continue
            cells = [c.strip() for c in split_top(r, "&")]
            if len(cells) != 3:
                raise BuildError("glossary %r: row with %d cells: %r" % (title, len(cells), r[:80]))
            rows.append({
                "symbol_html": inl.html(cells[0], where), "meaning_html": inl.html(cells[1], where),
                "context_html": inl.html(cells[2], where), "symbol_tex": cells[0],
                "match_terms": match_terms_of(cells[0]),
            })
        tables.append({"id": "glossary-%d" % (len(tables) + 1), "title": title, "rows": rows})
    return tables


def build_touchstone_payload(glossary):
    ts = []
    for t in TOUCHSTONES:
        d = dict(t)
        d["lean_url"] = ("%s/blob/%s/%s" % (REPO_URL, MONOGRAPH_TAG, t["lean_module"])) if t["lean_module"] else None
        ts.append(d)
    by_id = {t["id"]: t for t in TOUCHSTONES}
    axes = ["I", "II", "III", "IV", "V"]
    cols = ANCHORS + BASELINES
    cells = {c: {ax: by_id[c]["behavior"].get(ax, "—") for ax in axes} for c in cols}
    return {"schema_version": "1.0", "glossary": glossary, "touchstones": ts,
            "matrix": {"axes": axes, "columns": cols, "cells": cells}, "env_touchstones": ENV_TOUCHSTONES}


DECK_KEYS = ["slug", "module", "title", "target_id", "related_ids", "touchstones"]
RUNG_KEYS = ["stem", "correct", "confirm"]
X_KEYS = ["option", "tag", "touchstone", "diagnosis"]
RUNG_NAMES = {"1": "Type / Polarity Check", "2": "Touchstone Elimination",
              "3": "Load-Bearing Hypothesis / Heresy Probe"}


def parse_bank():
    lines = BANK_SRC.read_text(encoding="utf-8").split("\n")
    decks = []
    deck = rung = x = None
    for no, raw in enumerate(lines, 1):
        ln = raw.rstrip("\n")
        if not ln.strip() or ln.lstrip().startswith("#"):
            continue
        if ln.startswith("@deck "):
            deck = {"id": ln.split()[1], "_raw": {}, "rungs": []}
            decks.append(deck)
            rung = x = None
            continue
        if ln.startswith("@rung "):
            rung = {"rung": int(ln.split()[1]), "_raw": {}, "xs": []}
            deck["rungs"].append(rung)
            x = None
            continue
        if ln.strip() == "@x":
            x = {}
            rung["xs"].append(x)
            continue
        m = re.match(r"^([a-z_]+): (.*)$", ln)
        if not m:
            raise BuildError("%s:%d: cannot parse %r" % (BANK_SRC.name, no, ln[:60]))
        k, v = m.group(1), m.group(2).strip()
        if x is not None:
            if k not in X_KEYS or k in x:
                raise BuildError("%s:%d: bad distractor key %r" % (BANK_SRC.name, no, k))
            x[k] = v
        elif rung is not None:
            if k not in RUNG_KEYS or k in rung["_raw"]:
                raise BuildError("%s:%d: bad rung key %r" % (BANK_SRC.name, no, k))
            rung["_raw"][k] = v
        elif deck is not None:
            if k not in DECK_KEYS or k in deck["_raw"]:
                raise BuildError("%s:%d: bad deck key %r" % (BANK_SRC.name, no, k))
            deck["_raw"][k] = v
        else:
            raise BuildError("%s:%d: field outside deck" % (BANK_SRC.name, no))
    out = []
    for d in decks:
        miss = [k for k in DECK_KEYS if k not in d["_raw"]]
        if miss:
            raise BuildError("deck %s missing %s" % (d["id"], miss))
        if [r["rung"] for r in d["rungs"]] != [1, 2, 3]:
            raise BuildError("deck %s rungs must be 1,2,3" % d["id"])
        rungs = []
        for r in d["rungs"]:
            miss = [k for k in RUNG_KEYS if k not in r["_raw"]]
            if miss or len(r["xs"]) != 3:
                raise BuildError("deck %s rung %d: missing %s or %d distractors" % (d["id"], r["rung"], miss, len(r["xs"])))
            rid = "%s-R%d" % (d["id"], r["rung"])
            dis = []
            for j, xx in enumerate(r["xs"], 1):
                miss = [k for k in X_KEYS if k not in xx]
                if miss:
                    raise BuildError("%s distractor %d missing %s" % (rid, j, miss))
                dis.append({"id": "%s-X%d" % (rid, j), "option_tex": xx["option"], "misconception_tag": xx["tag"],
                            "refuting_touchstone": xx["touchstone"], "two_sentence_diagnosis": xx["diagnosis"]})
            rungs.append({"id": rid, "rung": r["rung"], "rung_name": RUNG_NAMES[str(r["rung"])],
                          "stem_tex": r["_raw"]["stem"],
                          "correct": {"id": rid + "-C", "option_tex": r["_raw"]["correct"],
                                      "confirmation": r["_raw"]["confirm"]},
                          "distractors": dis})
        raw = d["_raw"]
        out.append({"id": d["id"], "slug": raw["slug"], "module": raw["module"], "title": raw["title"],
                    "target_id": raw["target_id"],
                    "related_ids": [x.strip() for x in raw["related_ids"].split(",") if x.strip()],
                    "touchstones": [x.strip() for x in raw["touchstones"].split(",") if x.strip()],
                    "rungs": rungs})
    nq = sum(len(d["rungs"]) for d in out)
    nd = sum(len(r["distractors"]) for d in out for r in d["rungs"])
    return {"schema_version": "1.0", "bank_id": "mcq_bank_phase1", "reader_version": READER_VERSION,
            "monograph_tag": MONOGRAPH_TAG, "rung_names": RUNG_NAMES, "deck_count": len(out),
            "question_count": nq, "distractor_count": nd, "decks": out}


# --------------------------------------------------------------------------------------
# Icons, version, manifest
# --------------------------------------------------------------------------------------
ICON_SVG = (
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 512 512">'
    '<rect width="512" height="512" rx="92" fill="#1B365D"/>'
    '<path d="M256 100 L400 372 L112 372 Z" fill="#FFFFFF"/>'
    '<path d="M256 184 L336 336 L176 336 Z" fill="#1B365D"/>'
    '<circle cx="170" cy="420" r="16" fill="#FFFFFF"/><circle cx="342" cy="420" r="16" fill="#FFFFFF"/>'
    '</svg>\n')


def ensure_icons():
    d = READER / "icons"
    d.mkdir(parents=True, exist_ok=True)
    svg = d / "icon.svg"
    if not svg.exists():
        svg.write_text(ICON_SVG, encoding="utf-8")
    need = [s for s in (192, 512) if not (d / ("icon-%d.png" % s)).exists()]
    if not need:
        return
    from PIL import Image, ImageDraw  # noqa: WPS433
    for size in need:
        k = size / 512.0

        def P(x, y):
            return (round(x * k), round(y * k))
        img = Image.new("RGBA", (size, size), (0, 0, 0, 0))
        dr = ImageDraw.Draw(img)
        dr.rounded_rectangle([0, 0, size - 1, size - 1], radius=round(92 * k), fill=(0x1B, 0x36, 0x5D, 255))
        dr.polygon([P(256, 100), P(400, 372), P(112, 372)], fill=(255, 255, 255, 255))
        dr.polygon([P(256, 184), P(336, 336), P(176, 336)], fill=(0x1B, 0x36, 0x5D, 255))
        for cx in (170, 342):
            cxp, cyp = P(cx, 420)
            r = max(1, round(16 * k))
            dr.ellipse([cxp - r, cyp - r, cxp + r, cyp + r], fill=(255, 255, 255, 255))
        img.save(d / ("icon-%d.png" % size), format="PNG")


def git_version():
    r = subprocess.run(["git", "log", "-1", "--format=%h|%cI", "--abbrev=7", "--", "docs", "HomotopyCRM",
                        "blueprint", "references.bib"], cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0 or "|" not in r.stdout:
        raise BuildError("git log failed: %s %s" % (r.stdout, r.stderr))
    sha, iso = r.stdout.strip().split("|", 1)
    dt = datetime.datetime.fromisoformat(iso).astimezone(datetime.timezone.utc)
    return sha, dt.strftime("%Y-%m-%dT%H:%M:%SZ")


GENERATED = ["glossary_touchstones.json", "katex_macros.json", "claims_index.json", "lean_links.json",
             "mcq_bank_phase1.json", "reader_sections.json"]
ALL_DATA = sorted(GENERATED + ["version.json", "asset_manifest.json"])


def reader_files():
    files = []
    for p in sorted(READER.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(READER)
        if any(part.startswith(".") for part in rel.parts):
            continue
        files.append(rel.as_posix())
    return files


def compute_bundle_hash(out_dir: pathlib.Path) -> str:
    h = hashlib.sha256()
    parts = {}
    for rel in reader_files():
        if rel.startswith("data/"):
            continue
        parts[rel] = (READER / rel).read_bytes()
    for name in GENERATED:
        parts["data/" + name] = (out_dir / name).read_bytes()
    for rel in sorted(parts):
        h.update(rel.encode("utf-8") + b"\0" + hashlib.sha256(parts[rel]).digest())
    return h.hexdigest()[:12]


def katex_macros():
    txt = CH00_TEX.read_text(encoding="utf-8").split("\n")[:22]
    macros = {}
    for l in txt:
        m = re.match(r"\\newcommand\{(\\[A-Za-z]+)\}\{(.*)\}\s*$", l.strip())
        if m:
            macros[m.group(1)] = m.group(2)
    macros["\\Eff"] = "\\mathcal{E}\\mathrm{ff}"
    macros["\\Prism"] = "\\mathbf{\\Delta}"
    macros["\\CohesiveQuad"] = "\\Pi \\dashv \\mathrm{Disc} \\dashv \\Gamma \\dashv \\mathrm{Codisc}"
    return macros


# --------------------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------------------
def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-data", default=str(READER / "data"))
    args = ap.parse_args()
    out_dir = pathlib.Path(args.out_data)
    out_dir.mkdir(parents=True, exist_ok=True)

    warnings: list = []
    ensure_icons()
    claims = parse_claims()
    lean = build_lean_links()
    bank = parse_bank()
    inv, main_num = scan_numbering()

    ch00_lines = CH00_TEX.read_text(encoding="utf-8").split("\n")
    s0 = next(i for i, l in enumerate(ch00_lines) if l.startswith("\\chapter{Invitation"))
    e0 = next(i for i, l in enumerate(ch00_lines) if l.strip() == "\\endgroup")
    ml = MAIN_TEX.read_text(encoding="utf-8").split("\n")
    c1s = next(i for i, l in enumerate(ml) if l.startswith("\\chapter{Foundations of Categorical Reverse Mathematics}"))
    c1e = next(i for i, l in enumerate(ml) if l.startswith("\\chapter{The Choice-Geometry"))

    # label table
    label_info = {}
    anchors_used = {}

    def register(lab, ent, module, in_slice):
        if lab in label_info:
            raise BuildError("duplicate label %s" % lab)
        anchor = None
        if in_slice:
            anchor = "top" if ent["kind"] == "chapter" else anchor_of(lab)
            if anchor in anchors_used and anchors_used[anchor] != lab and anchor != "top":
                raise BuildError("anchor collision %s: %s vs %s" % (anchor, lab, anchors_used[anchor]))
            anchors_used[anchor] = lab
        label_info[lab] = {"module": module if in_slice else None, "anchor": anchor, "number": ent["number"],
                           "display": ent["display"], "kind": ent["kind"], "in_slice": in_slice}

    for lab, ent in inv.labels.items():
        register(lab, ent, "invitation", True)
    for lab, ent in main_num.labels.items():
        in_slice = ent["file"] == "main" and c1s + 1 <= ent["line"] <= c1e
        register(lab, ent, "chapter1", in_slice)
    for alias, target in ALIASES.items():
        if target not in label_info:
            raise BuildError("alias target %s missing" % target)
        info = dict(label_info[target])
        info["alias_of"] = target
        label_info[alias] = info

    inl = Inline(label_info, warnings)
    # entities by position: invitation uses file key "ch00"; main/ch07 share the main numberer
    entities = {}
    entities.update(inv.by_pos)
    entities.update(main_num.by_pos)

    deck_meta = [{"id": d["id"], "target_id": d["target_id"], "related_ids": d["related_ids"]} for d in bank["decks"]]
    mod_inv = build_module("invitation", "Invitation: Russell's Socks, Two Ways",
                           "docs/ch00_invitation_russells_socks.tex", "ch00",
                           "\n".join(ch00_lines[s0:e0]), s0, entities, label_info, inl, claims, deck_meta)
    mod_c1 = build_module("chapter1", "Chapter 1: Foundations of Categorical Reverse Mathematics",
                          "docs/categorical_reverse_mathematics.tex", "main",
                          "\n".join(ml[c1s:c1e]), c1s, entities, label_info, inl, claims, deck_meta)
    glossary = parse_glossary(inl)

    sections_payload = {"schema_version": "1.0", "modules": [mod_inv, mod_c1], "labels": label_info,
                        "unresolved_refs": sorted(set(inl.unresolved)), "build_warnings": warnings}

    jdump(out_dir / "katex_macros.json", katex_macros())
    jdump(out_dir / "lean_links.json", lean)
    jdump(out_dir / "claims_index.json", {"count": len(claims), "claims": claims})
    jdump(out_dir / "glossary_touchstones.json", build_touchstone_payload(glossary))
    jdump(out_dir / "reader_sections.json", sections_payload)
    jdump(out_dir / "mcq_bank_phase1.json", bank, indent=2)

    sha, built = git_version()
    bundle_hash = compute_bundle_hash(out_dir)
    jdump(out_dir / "version.json", {"reader_version": READER_VERSION, "monograph_tag": MONOGRAPH_TAG,
                                     "git_sha": sha, "built_utc": built, "bundle_hash": bundle_hash}, indent=2)
    files = ["./"] + ["./" + r for r in reader_files() if r != "sw.js" and not r.startswith("data/")]
    files += ["./data/" + n for n in ALL_DATA]
    jdump(out_dir / "asset_manifest.json", {"bundle_hash": bundle_hash, "files": sorted(set(files))}, indent=2)

    print("reader %s | monograph %s | git %s | built %s | bundle %s" % (READER_VERSION, MONOGRAPH_TAG, sha, built, bundle_hash))
    for n in ALL_DATA:
        print("  %-28s %9d bytes" % (n, (out_dir / n).stat().st_size))
    print("claims=%d lean_decls=%d decks=%d questions=%d distractors=%d" % (
        len(claims), lean["count"], bank["deck_count"], bank["question_count"], bank["distractor_count"]))
    print("glossary tables=%d rows=%d" % (len(glossary), sum(len(t["rows"]) for t in glossary)))
    print("unresolved refs: %d %s" % (len(sections_payload["unresolved_refs"]), sections_payload["unresolved_refs"][:20]))
    if warnings:
        print("BUILD WARNINGS (%d):" % len(warnings))
        for w in warnings[:60]:
            print("  -", w)
        return 1
    print("BUILD OK (0 warnings)")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except BuildError as e:
        print("BUILD ERROR:", e)
        sys.exit(2)
