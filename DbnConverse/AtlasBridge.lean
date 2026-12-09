/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/dbn_converse/DbnConverse/AtlasBridge.lean in ChironTheCentaur/rh-lab (a private research repository) at commit 1527ca4fc305723deebc2be5802aa26e87f3be57.
The five definitions marked as copied in this file are copied verbatim from facebookresearch/atlas-lean,
MathlibExt/NumberTheory/DeBruijnNewman.lean at commit 27f7c26a18c2d1414c6a91d2c672ee0e391276ca
(Copyright (c) Meta Platforms, Inc. and affiliates, Apache License, Version 2.0); controls/atlas_fidelity.py
checks the copy against that file.
-/
/-
**ATLAS's de Bruijn–Newman statements, for ATLAS's own definitions.**

facebookresearch/atlas-lean states the de Bruijn–Newman objects in
`MathlibExt/NumberTheory/DeBruijnNewman.lean` and lists Rodgers–Tao's theorem as wanted in
`WantedExt/NumberTheory/DeBruijnNewmanWanted.lean` (`rodgersTaoNegativeTime_wanted`), both at commit
`27f7c26a18c2d1414c6a91d2c672ee0e391276ca`. ATLAS builds on another Lean toolchain and cannot be
imported here, so the five definitions below (`phiTerm`, `phi`, `H`, `ZerosAllReal`,
`deBruijnNewmanConstant`) are copied from that file token for token, without their doc comments
(Copyright (c) Meta Platforms, Inc. and affiliates, Apache License 2.0). The copy is checked against
the pinned file by `controls/atlas_fidelity.py` in the standalone package.

The bridge is `H_eq`: ATLAS's `H` is rh-lab's `DeBruijnNewman.H`. Then:

* `rodgersTaoNegativeTime` is the wanted statement verbatim: for every `lam < 0`, `H lam` has a
  non-real zero (Rodgers–Tao 2020; proof here along Dobner's route, `Dobner.exists_nonreal_zero_H`);
* `newman_threshold` is ATLAS's blueprint node "Newman's threshold theorem" (not formalised there):
  a real `Λ ≤ 1/2` with `ZerosAllReal lam ↔ Λ ≤ lam` for every real `lam`, and it is ATLAS's
  `deBruijnNewmanConstant` (`deBruijnNewmanConstant_eq`);
* `riemannHypothesis_iff_zerosAllReal_zero`, `zero_le_deBruijnNewmanConstant`,
  `riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero`: RH ⇔ all zeros of `H 0` real, `Λ ≥ 0`,
  RH ⇔ `Λ = 0`, all for ATLAS's real-valued `Λ`.

Nothing here is new mathematics: it restates results of this package for ATLAS's definitions.
-/
import DbnConverse.LambdaZero
import DbnConverse.Newman
import DbnConverse.Bound

namespace DbnConverse.Atlas

open Real MeasureTheory

-- Copied from atlas-lean MathlibExt/NumberTheory/DeBruijnNewman.lean @ 27f7c26a (definitions only).
noncomputable def phiTerm (u : ℝ) (n : ℕ) : ℝ :=
  (2 * π ^ 2 * (n + 1 : ℝ) ^ 4 * Real.exp (9 * u) -
    3 * π * (n + 1 : ℝ) ^ 2 * Real.exp (5 * u)) *
    Real.exp (-π * (n + 1 : ℝ) ^ 2 * Real.exp (4 * u))

noncomputable def phi (u : ℝ) : ℝ :=
  ∑' n : ℕ, phiTerm u n

noncomputable def H (lam : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (lam * u ^ 2) * phi u : ℝ) : ℂ) *
    Complex.cos (z * (u : ℂ))

def ZerosAllReal (lam : ℝ) : Prop :=
  ∀ z : ℂ, H lam z = 0 → z.im = 0

noncomputable def deBruijnNewmanConstant : ℝ :=
  sInf { lam : ℝ | ZerosAllReal lam }
-- End of the copied definitions.

/-- ATLAS's kernel is rh-lab's `Φ`. -/
theorem phi_eq : phi = DeBruijnNewman.Φ := by
  funext u
  rfl

/-- **The bridge**: ATLAS's `H` is rh-lab's `DeBruijnNewman.H`. -/
theorem H_eq : H = DeBruijnNewman.H := by
  funext lam z
  rfl

/-- ATLAS's real-rootedness is membership in rh-lab's `deBruijnNewmanSet`. -/
theorem zerosAllReal_iff (lam : ℝ) : ZerosAllReal lam ↔ lam ∈ DeBruijnNewman.deBruijnNewmanSet := by
  rw [ZerosAllReal, H_eq]
  rfl

/-- **ATLAS's `rodgersTaoNegativeTime_wanted`, verbatim**: for every real `lam < 0`, not every zero
of `H lam` is real (Rodgers–Tao 2020; proved here along Dobner's route). -/
theorem rodgersTaoNegativeTime :
    ∀ lam : ℝ, lam < 0 → ¬ ZerosAllReal lam := by
  intro lam hlam hreal
  obtain ⟨z, hz, him⟩ := Dobner.exists_nonreal_zero_H hlam
  exact him ((zerosAllReal_iff lam).mp hreal z hz)

/-- **Newman's threshold theorem** (ATLAS blueprint node, not formalised in ATLAS): there is a real
`Λ ≤ 1/2` such that every zero of `H lam` is real exactly when `Λ ≤ lam`. -/
theorem newman_threshold :
    ∃ Λ : ℝ, Λ ≤ 1 / 2 ∧ ∀ lam : ℝ, ZerosAllReal lam ↔ Λ ≤ lam := by
  obtain ⟨Λ, -, hle, hiff⟩ := Newman.exists_deBruijnNewmanConstant_real
  exact ⟨Λ, hle, fun lam => (zerosAllReal_iff lam).trans (hiff lam)⟩

/-- The threshold of `newman_threshold` is ATLAS's `deBruijnNewmanConstant`, and it is rh-lab's
extended-real constant. -/
theorem deBruijnNewmanConstant_eq :
    ((deBruijnNewmanConstant : ℝ) : EReal) = DeBruijnNewman.deBruijnNewmanConstant ∧
      ∀ lam : ℝ, ZerosAllReal lam ↔ deBruijnNewmanConstant ≤ lam := by
  obtain ⟨Λ, hΛ, -, hiff⟩ := Newman.exists_deBruijnNewmanConstant_real
  have hset : { lam : ℝ | ZerosAllReal lam } = Set.Ici Λ := by
    ext lam
    exact (zerosAllReal_iff lam).trans (hiff lam)
  have hval : deBruijnNewmanConstant = Λ := by
    rw [deBruijnNewmanConstant, hset, csInf_Ici]
  refine ⟨by rw [hval, hΛ], fun lam => ?_⟩
  rw [hval]
  exact (zerosAllReal_iff lam).trans (hiff lam)

/-- RH ⇔ every zero of `H 0` is real (ATLAS blueprint node
"The Riemann hypothesis holds if and only if all zeros of H_0 are real"). -/
theorem riemannHypothesis_iff_zerosAllReal_zero : RiemannHypothesis ↔ ZerosAllReal 0 :=
  DeBruijnNewman.riemannHypothesis_iff_zero_mem_deBruijnNewmanSet.trans (zerosAllReal_iff 0).symm

/-- **Newman's conjecture** for ATLAS's real-valued constant: `0 ≤ Λ`. -/
theorem zero_le_deBruijnNewmanConstant : 0 ≤ deBruijnNewmanConstant := by
  have h := Dobner.newmanConjecture
  rw [RodgersTao.NewmanConjecture, ← deBruijnNewmanConstant_eq.1] at h
  exact_mod_cast h

/-- **RH ⇔ `Λ = 0`** for ATLAS's real-valued constant. -/
theorem riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero :
    RiemannHypothesis ↔ deBruijnNewmanConstant = 0 := by
  rw [DbnConverse.riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero, ← deBruijnNewmanConstant_eq.1]
  exact ⟨fun h => by exact_mod_cast h, fun h => by rw [h]; rfl⟩

end DbnConverse.Atlas
