#!/usr/bin/env python3
"""Statement fidelity against facebookresearch/atlas-lean (pinned commit 27f7c26a).

    python3 -I controls/atlas_fidelity.py --atlas ATLAS_CHECKOUT   # compare with an atlas-lean checkout at the pin
    python3 -I controls/atlas_fidelity.py --selftest               # every planted mutation must be caught

Checks, each refusing on failure:
  1. the two atlas-lean files hash to the pinned sha256 (so the comparison is with the pinned bytes);
  2. the five definitions copied into DbnConverse/AtlasBridge.lean (between the "-- Copied from" and
     "-- End of the copied definitions." markers) are, line for line, the definitions of
     MathlibExt/NumberTheory/DeBruijnNewman.lean with doc comments removed (each definition runs from its
     `def` line to the next blank line); the two sets of definitions are compared by name, as sets;
  3. the statement of WantedExt's `rodgersTaoNegativeTime_wanted` is, whitespace-normalised, the statement of
     `DbnConverse.Atlas.rodgersTaoNegativeTime`.
Exit 0 only when all pass.
"""
import argparse, hashlib, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
PIN = "27f7c26a18c2d1414c6a91d2c672ee0e391276ca"
DEFS = "MathlibExt/NumberTheory/DeBruijnNewman.lean"
WANTED = "WantedExt/NumberTheory/DeBruijnNewmanWanted.lean"
SHA = {DEFS: "d87bb96fd1c520d972d225193aa6d5bfdcaf4c53a86f75d4ee8a73828d187569",
       WANTED: "e0cab864c1f2b0a4dd25fa7c86de53c41b36ca96df43ebe8d8f08a2eee5884af"}
OURS = os.path.join(PKG, "DbnConverse", "AtlasBridge.lean")
NAMES = {"phiTerm", "phi", "H", "ZerosAllReal", "deBruijnNewmanConstant"}
DEF_LINE = re.compile(r"^(?:noncomputable )?def (\w+)")


def defs(lines):
    """{name: tuple of lines} for every top-level def, from its def line to the next blank line."""
    out, i = {}, 0
    while i < len(lines):
        m = DEF_LINE.match(lines[i])
        if m:
            j = i
            while j < len(lines) and lines[j].strip():
                j += 1
            if m.group(1) in out:
                raise ValueError(f"def {m.group(1)} twice")
            out[m.group(1)] = tuple(l.rstrip() for l in lines[i:j])
            i = j
        else:
            i += 1
    return out


def our_block(text):
    a = text.index("-- Copied from atlas-lean")
    b = text.index("-- End of the copied definitions.")
    return text[a:b].splitlines()[1:]


def wanted_stmt(text, name):
    m = re.search(r"theorem_wanted " + re.escape(name) + r"\s*:(.*?)(?:\n\s*\n|\nend )", text, re.S)
    return " ".join(m.group(1).split()) if m else None


def our_stmt(text, name):
    m = re.search(r"theorem " + re.escape(name) + r"\s*:(.*?):= by", text, re.S)
    return " ".join(m.group(1).split()) if m else None


def check(defs_text, wanted_text, ours_text, check_sha=True):
    fails = []
    if check_sha:
        for path, text in ((DEFS, defs_text), (WANTED, wanted_text)):
            h = hashlib.sha256(text.encode()).hexdigest()
            if h != SHA[path]:
                fails.append(f"sha256 of {path} is {h}, pinned {SHA[path]}")
    theirs = {k: v for k, v in defs(defs_text.splitlines()).items()}
    ours = defs(our_block(ours_text))
    if set(ours) != NAMES:
        fails.append(f"copied definitions {sorted(ours)} != {sorted(NAMES)}")
    if not NAMES <= set(theirs):
        fails.append(f"atlas file lacks {sorted(NAMES - set(theirs))}")
    for n in sorted(NAMES & set(ours) & set(theirs)):
        if ours[n] != theirs[n]:
            fails.append(f"definition {n} differs:\n  atlas: {theirs[n]}\n  ours:  {ours[n]}")
    w, o = wanted_stmt(wanted_text, "rodgersTaoNegativeTime_wanted"), our_stmt(ours_text, "rodgersTaoNegativeTime")
    if w is None or o is None or w != o:
        fails.append(f"rodgersTaoNegativeTime statement differs:\n  atlas: {w}\n  ours:  {o}")
    return fails


def selftest(defs_text, wanted_text, ours_text):
    ok = not check(defs_text, wanted_text, ours_text, check_sha=False)
    print(("PASS" if ok else "FAIL") + "  honest copy accepted")
    plants = [
        ("exponent 9 -> 8 in phiTerm", lambda t: t.replace("Real.exp (9 * u)", "Real.exp (8 * u)", 1)),
        ("Ioi 0 -> Ioi 1 in H", lambda t: t.replace("Set.Ioi (0 : ℝ)", "Set.Ioi (1 : ℝ)", 1)),
        ("z.im = 0 -> z.re = 0", lambda t: t.replace("z.im = 0", "z.re = 0", 1)),
        ("sInf -> sSup", lambda t: t.replace("sInf {", "sSup {", 1)),
        ("a definition dropped", lambda t: t.replace("noncomputable def phi (u", "noncomputable def phi' (u", 1)),
        ("wanted statement lam < 0 -> lam ≤ 0", lambda t: t.replace("lam < 0 → ¬ ZerosAllReal lam := by", "lam ≤ 0 → ¬ ZerosAllReal lam := by", 1)),
    ]
    for name, mut in plants:
        m = mut(ours_text)
        if m == ours_text:
            print(f"FAIL  plant '{name}' did not apply"); ok = False; continue
        caught = bool(check(defs_text, wanted_text, m, check_sha=False))
        print(("PASS" if caught else "FAIL") + f"  plant '{name}' caught")
        ok &= caught
    caught = bool(check(defs_text + " ", wanted_text, ours_text))
    print(("PASS" if caught else "FAIL") + "  plant 'one byte added to the atlas file' caught by the sha pin")
    return ok & caught


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--atlas", help=f"path to an atlas-lean checkout at {PIN}")
    ap.add_argument("--selftest", action="store_true")
    a = ap.parse_args()
    if not a.atlas:
        sys.exit("give --atlas ATLAS_CHECKOUT (git clone https://github.com/facebookresearch/atlas-lean; "
                 f"git -C atlas-lean checkout {PIN})")
    rd = lambda p: open(p, encoding="utf-8", newline="").read()
    d, w, o = rd(os.path.join(a.atlas, DEFS)), rd(os.path.join(a.atlas, WANTED)), rd(OURS)
    if a.selftest:
        sys.exit(0 if selftest(d, w, o) else 1)
    fails = check(d, w, o)
    for f in fails:
        print("FAIL", f)
    print("PASS: 5 definitions and the rodgersTaoNegativeTime statement match atlas-lean @ " + PIN[:8]
          if not fails else f"FAIL: {len(fails)} check(s)")
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
