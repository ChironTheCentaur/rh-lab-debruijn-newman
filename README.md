# The de Bruijn–Newman constant in Lean 4: RH ⇔ Λ ≤ 0, Newman's conjecture Λ ≥ 0, so RH ⇔ Λ = 0

Author: Sky ([@ChironTheCentaur](https://github.com/ChironTheCentaur)). Standalone package, 2026-12-09.

> **AI disclosure.** The Lean proofs and this package were written with AI assistance (Claude, by Anthropic), under
> the author's direction. The results are listed only because the Lean kernel checks them here and `#print axioms`
> shows nothing beyond Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **The Riemann hypothesis is NOT proved here.** RH ⇔ Λ = 0 is an equivalence. No result here has a hypothesis,
> and none uses an external proof of RH or GRH.

## The theorems

`H_t(z) = ∫_0^∞ e^{tu²} Φ(u) cos(zu) du`, with Riemann's kernel `Φ`, and `Λ` is the infimum of the times `t` at
which every zero of `H_t` is real, taken in `EReal` (so the definition does not assume `Λ` is finite).
`RiemannHypothesis` is Mathlib's.

```lean
def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)
```

```lean
def deBruijnNewmanSet : Set ℝ := {t | ∀ z : ℂ, H t z = 0 → z.im = 0}
```

```lean
def deBruijnNewmanConstant : EReal := sInf ((fun t : ℝ => (t : EReal)) '' deBruijnNewmanSet)
```

| result | Lean name |
|---|---|
| RH ⇔ Λ ≤ 0 | `DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_le_zero` |
| Λ ≤ 1/2 (de Bruijn 1950) | `DbnConverse.deBruijnNewmanConstant_le_half` |
| Λ is a real number, Λ ≤ 1/2, and H_t is real-rooted exactly for t ≥ Λ (Newman 1976) | `DbnConverse.Newman.exists_deBruijnNewmanConstant_real` |
| for t < 0, H_t has a non-real zero (Rodgers–Tao 2020, along Dobner's proof) | `DbnConverse.Dobner.exists_nonreal_zero_H` |
| Λ ≥ 0 (Newman's conjecture) | `DbnConverse.Dobner.newmanConjecture` |
| **RH ⇔ Λ = 0** | `DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero` |

```lean
theorem riemannHypothesis_iff_deBruijnNewmanConstant_le_zero :
    RiemannHypothesis ↔ deBruijnNewmanConstant ≤ 0 :=
```

```lean
theorem exists_deBruijnNewmanConstant_real :
    ∃ Λ : ℝ, deBruijnNewmanConstant = Λ ∧ Λ ≤ 1 / 2 ∧
      ∀ t : ℝ, t ∈ deBruijnNewmanSet ↔ Λ ≤ t := by
```

```lean
theorem exists_nonreal_zero_H {t : ℝ} (ht : t < 0) : ∃ z : ℂ, H t z = 0 ∧ z.im ≠ 0 := by
```

```lean
theorem riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero :
    RiemannHypothesis ↔ deBruijnNewmanConstant = 0 :=
```

Routes. RH ⇔ Λ ≤ 0 from `H_0(z) = ξ((1+iz)/2)/8`, Pólya's up-set (Laguerre–Pólya class) and closedness of the set
(Hurwitz). Λ ≤ 1/2 by de Bruijn's strip lemma. Λ > −∞ not by Newman's kernel characterisation but by a zero of Φ off
the imaginary axis, certified by rational interval arithmetic and checked by `decide +kernel`, then Hurwitz. Λ ≥ 0
follows A. Dobner, "A new proof of Newman's conjecture and a generalization" (arXiv:2005.05142), with Stirling replaced
by digamma asymptotics and the contour shift of ξ replaced by a Dirichlet-series expansion on Re w ≥ 2.

## ATLAS's statements, for ATLAS's own definitions

facebookresearch/atlas-lean defines the same objects in `MathlibExt/NumberTheory/DeBruijnNewman.lean` (with a
real-valued Λ) and lists Rodgers–Tao as wanted (`rodgersTaoNegativeTime_wanted`). `DbnConverse/AtlasBridge.lean`
copies ATLAS's five definitions token for token, proves that ATLAS's `H` is this package's `H`, and proves:

| ATLAS item | Lean name here |
|---|---|
| `rodgersTaoNegativeTime_wanted`, verbatim | `DbnConverse.Atlas.rodgersTaoNegativeTime` |
| blueprint node "Newman's threshold theorem" (not formalised in ATLAS) | `DbnConverse.Atlas.newman_threshold`, `DbnConverse.Atlas.deBruijnNewmanConstant_eq` |
| blueprint node "RH holds iff all zeros of H_0 are real" | `DbnConverse.Atlas.riemannHypothesis_iff_zerosAllReal_zero` |
| RH ⇔ Λ = 0 for ATLAS's real-valued Λ | `DbnConverse.Atlas.riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero` |

```lean
theorem rodgersTaoNegativeTime :
    ∀ lam : ℝ, lam < 0 → ¬ ZerosAllReal lam := by
```

```lean
theorem newman_threshold :
    ∃ Λ : ℝ, Λ ≤ 1 / 2 ∧ ∀ lam : ℝ, ZerosAllReal lam ↔ Λ ≤ lam := by
```

ATLAS's other wanted item, Platt–Trudgian's real-rootedness at time 1/5, is not proved here.

## Credit and other Lean work (searched 2026-12-09)

The mathematics is de Bruijn's (1950), Newman's (1976), Rodgers–Tao's (Forum Math. Pi 8 (2020) e6) and Dobner's
(arXiv:2005.05142). Every Lean formalisation we know of, beside this one:

| work | public since | RH ⇔ Λ ≤ 0 | Λ ≥ 0 | Λ finite, real-rooted ⇔ t ≥ Λ | other |
|---|---|---|---|---|---|
| DrMurphyIsIn/newman-lambda-nonneg (Arda dbn island), Zenodo 10.5281/zenodo.23287832 | by 2026-10-19 (`dbn_newman` in DrMurphyIsIn/riemann-hypothesis-lean; archived page of that date) | not stated | yes, `dbn_newman`, Dobner's route | not stated | Λ ≤ 9/32 from OpenAI's 7/8 half-plane (DrMurphyIsIn/qrh-debruijn-newman); Λ ≤ 0.2811857 from Liu's half-plane (DrMurphyIsIn/riemann-hypothesis-lean) |
| ChironTheCentaur/rh-lab-public (this code, as problems/dbn_converse) | v0.1.0, 2026-11-26 | yes | yes | yes | |
| sebastiaoabreu/debruijn-newman-lean, Zenodo 10.5281/zenodo.24877802 | v1.0.0, 2026-12-05 | yes, as RH ⇔ every H_t with t > 0 real-rooted | yes, `newman_conjecture`, Dobner's route | under RH (`onlyRealZeros_H_iff`) | real-valued Λ; `deBruijnNewmanConstant_eq_zero` under RH |
| this package | 2026-12-09 | yes | yes | yes | ATLAS's definitions and wanted statement, verbatim |

Read from each repository's README on 2026-12-09; we did not build those repositories. So Λ ≥ 0 in Lean is not new
here: DrMurphyIsIn's is the earliest public one we found. What this package adds is the whole chain in one
build (RH ⇔ Λ ≤ 0, Λ ≤ 1/2, Newman's threshold theorem with Λ finite, Λ ≥ 0, RH ⇔ Λ = 0, none with a hypothesis)
and the bridge to ATLAS's exact statements.

## What is in the package

The import closure of the results, 39 modules (9363 lines of Lean) under their original module names.
Mathlib, PrimeNumberTheoremAnd (Hadamard factorization, digamma and Gamma bounds; pinned `127b50e3`) and LeanCert
(interval arithmetic) are fetched at build time. Mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean v4.35.0. Some
PrimeNumberTheoremAnd modules contain `sorry` in declarations these results do not use; the axiom audit is what
shows that. Source commit: `1527ca4fc305723deebc2be5802aa26e87f3be57`.

## Verify it

```
python3 check.py
```

It runs `lake exe cache get` and `lake build` (every module), then:

* `AxiomAudit.lean`: 294 `#print axioms` lines. PASS needs every one to report only standard axioms, and the
  set of reported names to equal the set listed.
* `PlantedSorry.lean`: a planted `sorry` that the audit must report as `sorryAx`, so the audit is shown able to fail.
* `controls/*Plant.lean`: the false variants listed in `controls/EXPECT.json` (Λ < 0, a strict threshold, a non-real zero at t > 0, a shifted
  certificate, …) that must fail at exactly the marked lines, beside true restatements, which must be accepted.
* `MANIFEST.sha256`: every checked file hashes to the shipped bytes.

It writes `CHECK_RESULT.json` and exits 0 only on PASS.

Fidelity of the ATLAS copy:

```
git clone https://github.com/facebookresearch/atlas-lean
git -C atlas-lean checkout 27f7c26a18c2d1414c6a91d2c672ee0e391276ca
python3 -I controls/atlas_fidelity.py --atlas atlas-lean              # sha256-pinned files, definitions line for line
python3 -I controls/atlas_fidelity.py --atlas atlas-lean --selftest   # every planted mutation must be caught
```

## Cite

See `CITATION.cff`.
