import DbnConverse
-- Control for AtlasBridge: the lines marked FAIL must each fail; nothing else may. Each is a near miss.
open DbnConverse.Atlas

-- 1. non-real zeros at positive times (false: H_t is real-rooted for t ≥ 1/2)
example : ∀ lam : ℝ, 0 < lam → ¬ ZerosAllReal lam := rodgersTaoNegativeTime -- FAIL
-- 2. at lam = 0 itself (that is ¬RH, not proved)
example : ∀ lam : ℝ, lam ≤ 0 → ¬ ZerosAllReal lam := rodgersTaoNegativeTime -- FAIL
-- 3. strict threshold
example : ∃ Λ : ℝ, Λ ≤ 1 / 2 ∧ ∀ lam : ℝ, ZerosAllReal lam ↔ Λ < lam := newman_threshold -- FAIL
-- 4. threshold bound 1/5 (Platt–Trudgian, not proved here)
example : ∃ Λ : ℝ, Λ ≤ 1 / 5 ∧ ∀ lam : ℝ, ZerosAllReal lam ↔ Λ ≤ lam := newman_threshold -- FAIL
-- 5. Λ > 0 (that is ¬RH)
example : 0 < deBruijnNewmanConstant := zero_le_deBruijnNewmanConstant -- FAIL
-- 6. RH ⇔ Λ = 1/2 (wrong constant)
example : RiemannHypothesis ↔ deBruijnNewmanConstant = 1 / 2 := riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero -- FAIL
-- 7. the bridge with a shifted time
example : H = fun lam z => DeBruijnNewman.H (lam + 1) z := H_eq -- FAIL

-- Positive controls: the true statements, retyped
example : ∀ lam : ℝ, lam < 0 → ¬ ZerosAllReal lam := rodgersTaoNegativeTime
example : 0 ≤ deBruijnNewmanConstant := zero_le_deBruijnNewmanConstant
example : RiemannHypothesis ↔ deBruijnNewmanConstant = 0 := riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero
example : RiemannHypothesis ↔ ZerosAllReal 0 := riemannHypothesis_iff_zerosAllReal_zero
example : H = DeBruijnNewman.H := H_eq
