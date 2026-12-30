module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Pinned `openai/math` F382 exponential transcendence statement signatures

Verbatim statement types from `openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`:
- `OAI.NumberTheory.Transcendence.schanuel`
- `OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture`
-/

@[expose] public section

namespace F382.Upstream

open IntermediateField

/-- Statement of `OAI.NumberTheory.Transcendence.schanuel`
(`lean/ComparatorChallenges/Schanuel.lean#L40-L41`). -/
def SchanuelStatement : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

/-- Statement of `OAI.NumberTheory.Transcendence.Exponential.four_exponentials_conjecture`
(`lean/ComparatorChallenges/FourExponentials.lean#L24-L27`). -/
def FourExponentialsStatement : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

end F382.Upstream
