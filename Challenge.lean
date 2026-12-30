module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Palomar Challenge: MathOverflow 503219 via Four Exponentials
-/

@[expose] public section

namespace F382.Upstream

open IntermediateField

def SchanuelStatement : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

def FourExponentialsStatement : Prop :=
  ∀ (x : Fin 2 → ℂ) (y : Fin 2 → ℂ),
    LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∃ i j : Fin 2, Transcendental ℚ (Complex.exp (x i * y j))

end F382.Upstream

namespace F382.Mathoverflow503219

theorem mathoverflow_503219_of_four_exponentials
    (h4exp : F382.Upstream.FourExponentialsStatement) :
    ∀ t : ℝ, 1 / (2 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (3 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (5 : ℂ) ^ (1 + t * Complex.I : ℂ) ≠ 0 := by
  sorry

end F382.Mathoverflow503219

end
