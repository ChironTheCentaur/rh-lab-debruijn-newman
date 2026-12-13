/-
Copyright (c) 2026 Skyler Niedzielski.
Upstream RH formalization: Copyright (c) 2026 OpenAI (`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1`, Apache-2.0).

Licensed under the Apache License, Version 2.0 (see `LICENSE`).
-/
import DbnConverse
import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures

/-!
# The de Bruijn–Newman Constant Equals Zero (`Λ = 0`) via `openai/math` RH

Composes our unconditional equivalence `RH ⇔ Λ = 0` (combining `RH ⇔ Λ ≤ 0` and Rodgers–Tao /
Dobner `Λ ≥ 0`) with `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` from
`openai/math` @ `0a7d702ba75db81ba09de7600adeefcd637588c1` (Apache 2.0, un-peer-reviewed).
-/

namespace DbnConverse

/-- **The de Bruijn–Newman constant (extended-real form) equals `0`**, via `openai/math` RH. -/
theorem deBruijnNewmanConstant_eq_zero_via_oai_rh :
    DeBruijnNewman.deBruijnNewmanConstant = 0 :=
  riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero.mp
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

namespace Atlas

/-- **The de Bruijn–Newman constant (ATLAS real-valued form) equals `0`**, via `openai/math` RH. -/
theorem deBruijnNewmanConstant_eq_zero_via_oai_rh :
    deBruijnNewmanConstant = 0 :=
  riemannHypothesis_iff_deBruijnNewmanConstant_eq_zero.mp
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- **All zeros of `H 0` are real**, via `openai/math` RH. -/
theorem zerosAllReal_zero_via_oai_rh : ZerosAllReal 0 :=
  riemannHypothesis_iff_zerosAllReal_zero.mp
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

end Atlas

end DbnConverse
