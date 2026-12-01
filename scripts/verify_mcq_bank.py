#!/usr/bin/env python3
"""Deterministic verification gates for the CRM-Reader data bundle and 54-question MCQ bank (Spec 07, Phase 1).

  python3 scripts/verify_mcq_bank.py           # gates G1-G11 (bundle, bank, KaTeX, JS syntax, determinism)
  python3 scripts/verify_mcq_bank.py --full    # additionally G12-G14 (monograph TeX gate, claims gate, frozen-source diff)

Writes logs/spec07/gate_summary.log and prints the same table. Exit status is non-zero when any gate fails.
Every sub-process (node, python3, git) is piped to its own logs/spec07/*.log file; pass/fail is decided
from exit codes and log contents.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
READER = ROOT / "home_page" / "reader"
DATA = READER / "data"
LOGS = ROOT / "logs" / "spec07"

DATA_FILES = ["asset_manifest.json", "claims_index.json", "glossary_touchstones.json", "katex_macros.json",
              "lean_links.json", "mcq_bank_phase1.json", "reader_sections.json", "version.json"]

EXPECTED_LABELS = {
    "inv:thm:main": "Theorem I.1", "inv:def:T1": "Definition I.2", "inv:prop:retract-trap": "Proposition I.3",
    "inv:def:T2": "Definition I.4", "inv:prop:irredundancy": "Proposition I.5", "inv:lem:coproducts-connected": "Lemma I.6",
    "inv:lem:five-sieves": "Lemma I.7", "inv:thm:thirty-one-misses": "Theorem I.8", "inv:rem:inhabited": "Remark I.9",
    "inv:lem:coherent-deduction": "Lemma I.10", "inv:thm:summit-morita": "Theorem I.11",
    "inv:prop:explicit-bi-interp": "Proposition I.12", "inv:thm:non-bi-interp": "Theorem I.13",
    "inv:tab:profiles": "Table I.1", "inv:tab:matrix": "Table I.2", "inv:fig:two-ridges": "Figure I.1",
    "inv:fig:d4-model": "Figure I.2", "inv:sec:crm": "§I.6",
    "def:comparison-triple": "Definition 1.2.1", "def:residuum": "Definition 1.2.2",
    "prop:tri-modal-factorization": "Proposition 1.2.3", "rem:framed-equipments": "Remark 1.2.4",
    "rem:anchor-witnesses": "Remark 1.2.5", "def:doctrinal-philosophy": "Definition 1.3.1",
    "prop:anti-casuistry-schism": "Proposition 1.3.2", "prin:conservation": "Principle 1.7.1",
    "tab:five-axis-master": "Table 1.1", "fig:comparison-triple-residuum": "Figure 1.1",
    "sec:finset-infinity": "§1.6", "sec:base-fiber": "§1.7",
}

FROZEN_PATHS = ["docs/categorical_reverse_mathematics.tex", "docs/ch00_invitation_russells_socks.tex",
                "docs/ch00_invitation_preamble.tex", "docs/ch07_sets_residuum.tex",
                "docs/technical_claims_foundations.md", "docs/technical_claims_foundations.xlsx",
                "HomotopyCRM", "blueprint", "references.bib", "lean-toolchain", "lake-manifest.json"]


def jload(name):
    return json.loads((DATA / name).read_text(encoding="utf-8"))


def run(cmd, logname, env=None):
    LOGS.mkdir(parents=True, exist_ok=True)
    path = LOGS / logname
    with open(path, "w", encoding="utf-8") as f:
        f.write("$ " + " ".join(cmd) + "\n")
        f.flush()
        r = subprocess.run(cmd, cwd=ROOT, stdout=f, stderr=subprocess.STDOUT, env=env)
        f.write("\n[exit=%d]\n" % r.returncode)
    return r.returncode, path.read_text(encoding="utf-8", errors="replace")


# ---- TeX-ish string utilities ------------------------------------------------------------------
def math_split(s):
    """Return (outside_text, [math_segments], balanced_flag)."""
    out, segs = [], []
    i, n = 0, len(s)
    ok = True
    while i < n:
        c = s[i]
        if c == "\\":
            out.append(s[i:i + 2])
            i += 2
            continue
        if c == "$":
            j = i + 1
            while j < n:
                if s[j] == "\\":
                    j += 2
                    continue
                if s[j] == "$":
                    break
                j += 1
            if j >= n:
                ok = False
                out.append(s[i:])
                break
            segs.append(s[i + 1:j])
            out.append(" ")
            i = j + 1
            continue
        out.append(c)
        i += 1
    return "".join(out), segs, ok


def bank_strings(bank):
    for d in bank["decks"]:
        yield d["id"] + ":title", d["title"]
        for r in d["rungs"]:
            yield r["id"] + ":stem", r["stem_tex"]
            yield r["correct"]["id"] + ":option", r["correct"]["option_tex"]
            yield r["correct"]["id"] + ":confirmation", r["correct"]["confirmation"]
            for x in r["distractors"]:
                yield x["id"] + ":option", x["option_tex"]
                yield x["id"] + ":touchstone", x["refuting_touchstone"]
                yield x["id"] + ":diagnosis", x["two_sentence_diagnosis"]


def walk_strings(blocks, where, out):
    for b in blocks or []:
        t = b["type"]
        if t in ("p", "h4"):
            out.append((where, b["html"]))
        elif t == "list":
            for it in b["items"]:
                out.append((where + ":label", it["label"]))
                walk_strings(it["blocks"], where, out)
        elif t == "env":
            w = "%s/%s" % (where, b.get("label") or b["number"])
            if b.get("title_html"):
                out.append((w + ":title", b["title_html"]))
            walk_strings(b["blocks"], w, out)
            if b.get("proof"):
                walk_strings(b["proof"], w + "/proof", out)
        elif t == "proof":
            walk_strings(b["blocks"], where + "/proof", out)
        elif t in ("table", "figure"):
            out.append((where + ":caption", b["caption_html"]))
            if t == "table":
                for row in b["header"] + b["rows"]:
                    for c in row:
                        out.append((where + ":cell", c))
        elif t == "epigraph":
            out.append((where + ":epigraph", b["quote_html"]))
            out.append((where + ":epigraph", b["attribution_html"]))


def section_html_strings(secs):
    out = []
    for m in secs["modules"]:
        if m.get("epigraph"):
            out.append((m["id"] + ":epigraph", m["epigraph"]["quote_html"]))
        walk_strings(m["intro_blocks"], m["id"] + "/intro", out)
        for s in m["sections"]:
            out.append(("%s/%s:title" % (m["id"], s["number"]), s["title_html"]))
            walk_strings(s["blocks"], "%s/%s" % (m["id"], s["number"]), out)
    return out


def count_blocks(blocks, acc):
    for b in blocks or []:
        t = b["type"]
        acc[t] = acc.get(t, 0) + 1
        if t == "env":
            if b.get("proof"):
                acc["proof"] = acc.get("proof", 0) + 1
            count_blocks(b["blocks"], acc)
            count_blocks(b.get("proof"), acc)
        elif t == "list":
            for it in b["items"]:
                count_blocks(it["blocks"], acc)
        elif t == "proof":
            count_blocks(b["blocks"], acc)


def sentence_count(s):
    # replace every math segment by a capital placeholder so sentences that start with a formula still split
    txt = re.sub(r"(?<!\\)\$(?:\\.|[^$\\])*\$", "X", s).strip()
    parts = re.split(r"(?<=[.!?])\s+(?=[A-Z\\(])", txt)
    # glue splits caused by abbreviations such as "I.5" / "vs."
    parts = [p for p in parts if p.strip()]
    return len(parts)


# ---- gates ---------------------------------------------------------------------------------------
class Gates:
    def __init__(self):
        self.rows = []

    def add(self, gid, desc, ok, detail):
        self.rows.append((gid, desc, bool(ok), detail))


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--full", action="store_true", help="also run G12-G14 (monograph gates, frozen-source diff)")
    args = ap.parse_args()
    LOGS.mkdir(parents=True, exist_ok=True)
    G = Gates()
    info = {}

    # G1 -------------------------------------------------------------------------------------------
    loaded, errs = {}, []
    for n in DATA_FILES:
        try:
            loaded[n] = jload(n)
        except Exception as e:  # noqa: BLE001
            errs.append("%s: %s" % (n, e))
    G.add("G1", "all 8 JSON bundles parse cleanly", not errs and len(loaded) == 8,
          "%d/8 parsed" % len(loaded) + ("; " + "; ".join(errs) if errs else ""))
    if errs:
        return finish(G, args, info)
    bank, secs, claims = loaded["mcq_bank_phase1.json"], loaded["reader_sections.json"], loaded["claims_index.json"]
    gl, lean, ver = loaded["glossary_touchstones.json"], loaded["lean_links.json"], loaded["version.json"]
    info["version"] = ver

    # G2 -------------------------------------------------------------------------------------------
    decks = bank["decks"]
    nq = sum(len(d["rungs"]) for d in decks)
    nd = sum(len(r["distractors"]) for d in decks for r in d["rungs"])
    nc = sum(1 for d in decks for r in d["rungs"] if r.get("correct"))
    rung_ok = all([r["rung"] for r in d["rungs"]] == [1, 2, 3] for d in decks)
    dist3 = all(len(r["distractors"]) == 3 for d in decks for r in d["rungs"])
    ids_ok = [d["id"] for d in decks] == ["D%02d" % i for i in range(1, 19)]
    mods = {m: sum(1 for d in decks if d["module"] == m) for m in ("invitation", "chapter1")}
    ok2 = (len(decks) == 18 and nq == 54 and nd == 162 and nc == 54 and rung_ok and dist3 and ids_ok
           and mods == {"invitation": 8, "chapter1": 10}
           and bank["deck_count"] == 18 and bank["question_count"] == 54 and bank["distractor_count"] == 162)
    G.add("G2", "18 decks / 54 questions / 162 distractors (8 Invitation + 10 Ch.1; rungs 1-3)", ok2,
          "%d decks, %d questions, %d distractors, %d correct; modules %s" % (len(decks), nq, nd, nc, mods))

    # G3 -------------------------------------------------------------------------------------------
    problems = []
    seen_ids = set()
    kebab = re.compile(r"^[A-Za-z0-9]+(-[A-Za-z0-9]+)*$")

    def need(val, where):
        if not isinstance(val, str) or not val.strip():
            problems.append("empty field " + where)

    for d in decks:
        for k in ("id", "slug", "module", "title", "target_id"):
            need(d.get(k), d["id"] + "." + k)
        for r in d["rungs"]:
            for k in ("id", "rung_name", "stem_tex"):
                need(r.get(k), r["id"] + "." + k)
            need(r["correct"].get("option_tex"), r["id"] + ".correct.option_tex")
            need(r["correct"].get("confirmation"), r["id"] + ".correct.confirmation")
            opts = [r["correct"]["option_tex"]] + [x["option_tex"] for x in r["distractors"]]
            if len(set(opts)) != len(opts):
                problems.append("duplicate option texts in " + r["id"])
            for ident in [r["id"], r["correct"]["id"]] + [x["id"] for x in r["distractors"]]:
                if ident in seen_ids:
                    problems.append("duplicate id " + ident)
                seen_ids.add(ident)
            for x in r["distractors"]:
                for k in ("id", "option_tex", "misconception_tag", "refuting_touchstone", "two_sentence_diagnosis"):
                    need(x.get(k), x["id"] + "." + k)
                if not kebab.match(x.get("misconception_tag", "")):
                    problems.append("tag not kebab-case: %s" % x.get("misconception_tag"))
    G.add("G3", "no missing fields, duplicate ids/options; tags kebab-case", not problems,
          "ok across %d questions" % nq if not problems else "; ".join(problems[:5]))

    # G4 -------------------------------------------------------------------------------------------
    labels = secs["labels"]
    cids = {c["id"] for c in claims["claims"]}
    unresolved = []
    for d in decks:
        for t in [d["target_id"]] + d["related_ids"]:
            if t not in labels and t not in cids:
                unresolved.append("%s -> %s" % (d["id"], t))
        if d["target_id"] not in labels and d["target_id"] not in cids:
            unresolved.append("target %s" % d["target_id"])
    n_ids = sum(1 + len(d["related_ids"]) for d in decks)
    G.add("G4", "every deck target_id / related_id resolves in reader_sections or claims_index", not unresolved,
          "%d ids resolved" % n_ids if not unresolved else "; ".join(unresolved[:6]))

    # G5 -------------------------------------------------------------------------------------------
    reg = {t["id"] for t in gl["touchstones"]}
    bad5 = ["%s:%s" % (d["id"], t) for d in decks for t in d["touchstones"] if t not in reg]
    bad5 += ["env %s:%s" % (k, t) for k, v in gl["env_touchstones"].items() for t in v if t not in reg]
    G.add("G5", "every deck / env touchstone id exists in the registry", not bad5,
          "%d registry entries" % len(reg) if not bad5 else "; ".join(bad5[:6]))

    # G6 / G7 --------------------------------------------------------------------------------------
    unbal, leftovers = [], []
    n_str = 0
    strings = list(bank_strings(bank)) + section_html_strings(secs)
    for where, s in strings:
        n_str += 1
        outside, segs, ok = math_split(s)
        if not ok:
            unbal.append(where)
        if len(re.findall(r"\\\[", s)) != len(re.findall(r"\\\]", s)):
            unbal.append(where + " \\[ \\]")
        if re.search(r"\\[A-Za-z]+", outside):
            leftovers.append(where)
    G.add("G6", "balanced $ and \\[ \\] across %d bank strings and section html fragments" % n_str, not unbal,
          "0 unbalanced" if not unbal else "; ".join(unbal[:6]))
    warns = secs.get("build_warnings", [])
    G.add("G7", "no stray \\commands outside math; build_warnings empty", not leftovers and not warns,
          "0 leftovers, %d build warnings" % len(warns) if not leftovers else "; ".join(leftovers[:6]))

    # G8 -------------------------------------------------------------------------------------------
    rc, log = run(["node", "scripts/reader_katex_smoke.cjs"], "g8_katex.log")
    m = re.search(r"\[gating\] math segments rendered: (\d+); failures: (\d+)", log)
    G.add("G8", "KaTeX renders every math segment (throwOnError)", rc == 0 and bool(m) and m.group(2) == "0" and "KATEX SMOKE: PASS" in log,
          ("%s segments, %s failures" % (m.group(1), m.group(2))) if m else "no summary in g8_katex.log")

    # G9 -------------------------------------------------------------------------------------------
    census = {}
    for mod in secs["modules"]:
        acc = {}
        count_blocks(mod["intro_blocks"], acc)
        for s in mod["sections"]:
            count_blocks(s["blocks"], acc)
        census[mod["id"]] = acc
    env_inv = census["invitation"].get("env", 0)
    env_c1 = census["chapter1"].get("env", 0)
    tables = sum(c.get("table", 0) for c in census.values())
    figures = sum(c.get("figure", 0) for c in census.values())
    proofs = sum(c.get("proof", 0) for c in census.values())
    label_bad = ["%s=%r(want %r)" % (k, labels.get(k, {}).get("display"), v) for k, v in EXPECTED_LABELS.items()
                 if labels.get(k, {}).get("display") != v]
    gl_ok = len(gl["glossary"]) == 5 and all(len(t["rows"]) >= 1 for t in gl["glossary"])
    lean_ok = lean["count"] == 152 and len(lean["decls"]) == 152 and all(v["line"] > 0 for v in lean["decls"].values())
    ok9 = (claims["count"] == 264 and len(claims["claims"]) == 264 and lean_ok and gl_ok and env_inv == 13 and env_c1 == 8
           and tables == 3 and figures == 3 and proofs == 11 and not label_bad)
    G.add("G9", "census: 264 claims, 152 Lean links, 5 glossary tables, 13+8 envs, 3 tables, 3 figures, 11 proofs, label numbers",
          ok9, "claims=%d lean=%d glossary=%d(rows=%d) envs=%d+%d tables=%d figures=%d proofs=%d%s" % (
              len(claims["claims"]), len(lean["decls"]), len(gl["glossary"]), sum(len(t["rows"]) for t in gl["glossary"]),
              env_inv, env_c1, tables, figures, proofs, ("; label mismatches: " + "; ".join(label_bad[:4])) if label_bad else
              "; %d label numbers match" % len(EXPECTED_LABELS)))

    # G10 ------------------------------------------------------------------------------------------
    tmp = pathlib.Path("/tmp/crm_reader_rebuild")
    rc, log = run([sys.executable, "scripts/build_reader_bundle.py", "--out-data", str(tmp)], "g10_rebuild.log")
    diffs = []
    for n in DATA_FILES:
        a = hashlib.sha256((DATA / n).read_bytes()).hexdigest()
        p = tmp / n
        b = hashlib.sha256(p.read_bytes()).hexdigest() if p.exists() else None
        if a != b:
            diffs.append(n)
    G.add("G10", "deterministic rebuild: all 8 data files byte-identical", rc == 0 and not diffs,
          "8/8 identical (sha256)" if rc == 0 and not diffs else "differs: %s (rc=%d)" % (diffs, rc))

    # G11 ------------------------------------------------------------------------------------------
    js = sorted(p for p in READER.rglob("*.js") if "/vendor/" not in p.as_posix())
    extra = [ROOT / "scripts" / "reader_katex_smoke.cjs", ROOT / "scripts" / "reader_logic_smoke.mjs"]
    lines, failed = [], []
    for p in js + extra:
        rc, _ = run(["node", "--check", str(p)], "g11_check_%s.log" % p.name)
        lines.append("%s rc=%d" % (p.relative_to(ROOT), rc))
        if rc != 0:
            failed.append(p.name)
    (LOGS / "g11_nodecheck.log").write_text("\n".join(lines) + "\n", encoding="utf-8")
    rc2, log2 = run(["node", "scripts/reader_logic_smoke.mjs"], "g11_logic.log")
    m2 = re.search(r"(\d+)/(\d+) checks passed", log2)
    G.add("G11", "node --check on every reader .js + engine logic smoke", not failed and rc2 == 0,
          "%d files syntax-clean; engine %s" % (len(js) + len(extra), (m2.group(0) if m2 else "no summary")) if not failed
          else "syntax errors: %s" % failed)

    # informational: two-sentence conformance --------------------------------------------------------
    nonconf = []
    for d in decks:
        for r in d["rungs"]:
            c = sentence_count(r["correct"]["confirmation"])
            if c != 2:
                nonconf.append("%s confirm=%d" % (r["id"], c))
            for x in r["distractors"]:
                c = sentence_count(x["two_sentence_diagnosis"])
                if c != 2:
                    nonconf.append("%s diag=%d" % (x["id"], c))
    info["sentences"] = nonconf

    if args.full:
        rc, log = run([sys.executable, "scripts/verify_monograph.py", "--tex-only"], "g12_verify_monograph.log")
        G.add("G12", "verify_monograph.py --tex-only (0 regressions)", rc == 0 and "VERIFICATION PASSED" in log,
              next((l for l in log.splitlines() if "VERIFICATION" in l), "no verdict")[:150])
        rc, log = run([sys.executable, "scripts/verify_technical_claims.py", "--check"], "g13_verify_claims.log")
        G.add("G13", "verify_technical_claims.py --check", rc == 0 and "STATUS: PASS" in log,
              "STATUS: PASS" if "STATUS: PASS" in log else "no PASS verdict")
        (LOGS / "g14_frozen_diff.log").write_text("", encoding="utf-8")
        r1 = subprocess.run(["git", "diff", "v2.3", "--"] + FROZEN_PATHS, cwd=ROOT, capture_output=True)
        r2 = subprocess.run(["git", "status", "--porcelain", "--"] + FROZEN_PATHS, cwd=ROOT, capture_output=True, text=True)
        with open(LOGS / "g14_frozen_diff.log", "w", encoding="utf-8") as f:
            f.write("$ git diff v2.3 -- <frozen paths>\n[diff bytes=%d, exit=%d]\n" % (len(r1.stdout), r1.returncode))
            f.write("$ git status --porcelain -- <frozen paths>\n%s[exit=%d]\n" % (r2.stdout, r2.returncode))
        G.add("G14", "0 diff bytes on docs/*.tex, claims catalog, HomotopyCRM/, blueprint/, references.bib vs v2.3",
              r1.returncode == 0 and len(r1.stdout) == 0 and r2.returncode == 0 and not r2.stdout.strip(),
              "diff bytes=%d; porcelain lines=%d" % (len(r1.stdout), len(r2.stdout.strip().splitlines())))

    return finish(G, args, info)


def dir_bytes(p: pathlib.Path) -> int:
    return sum(f.stat().st_size for f in p.rglob("*") if f.is_file())


def finish(G, args, info) -> int:
    ver = info.get("version", {})
    head = "Spec 07 Phase 1 — Gate Summary (reader %s · monograph %s · git %s · bundle %s)" % (
        ver.get("reader_version", "?"), ver.get("monograph_tag", "?"), ver.get("git_sha", "?"), ver.get("bundle_hash", "?"))
    out = [head, "=" * len(head), ""]
    w = max((len(r[1]) for r in G.rows), default=40)
    out.append("%-4s %-*s  %-6s %s" % ("Gate", w, "Check", "Result", "Detail"))
    out.append("-" * (14 + w + 40))
    for gid, desc, ok, detail in G.rows:
        out.append("%-4s %-*s  %-6s %s" % (gid, w, desc, "PASS" if ok else "FAIL", detail))
    if not args.full:
        out.append("(G12-G14 run with --full)")
    out.append("")
    if "sentences" in info:
        n = info["sentences"]
        out.append("Info: two-sentence conformance of confirmations/diagnoses: %d of 216 outside the 2-sentence heuristic%s" % (
            len(n), (" (" + ", ".join(n[:8]) + (", …" if len(n) > 8 else "") + ")") if n else ""))
        out.append("")
    if DATA.exists():
        out.append("Bundle sizes (bytes)")
        for n in DATA_FILES:
            p = DATA / n
            if p.exists():
                out.append("  data/%-28s %10d" % (n, p.stat().st_size))
        for sub in ("data", "js", "css", "vendor"):
            p = READER / sub
            if p.exists():
                out.append("  %-34s %10d" % (sub + "/ (total)", dir_bytes(p)))
        out.append("  %-34s %10d" % ("reader/ (whole PWA)", dir_bytes(READER)))
        out.append("")
    overall = all(r[2] for r in G.rows) and bool(G.rows)
    out.append("OVERALL: " + ("PASS" if overall else "FAIL"))
    text = "\n".join(out) + "\n"
    (LOGS / "gate_summary.log").write_text(text, encoding="utf-8")
    print(text)
    return 0 if overall else 1


if __name__ == "__main__":
    sys.exit(main())
