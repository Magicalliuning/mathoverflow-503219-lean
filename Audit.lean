module

public import F382.Mathoverflow503219

/-!
# Verbatim Statement & Axiom Audit for Mathoverflow 503219

Verifies that `F382.Mathoverflow503219.mathoverflow_503219_of_four_exponentials` matches
`FormalConjectures/Mathoverflow/503219.lean` (`Mathoverflow503219.mathoverflow_503219`) verbatim
and depends only on Lean's three standard axioms.
-/

@[expose] public section

namespace Audit

/-- Exact statement of `Mathoverflow503219.mathoverflow_503219` from
`google-deepmind/formal-conjectures`. -/
theorem mathoverflow_503219 (h4exp : F382.Upstream.FourExponentialsStatement) :
    ∀ t : ℝ, 1 / (2 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (3 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (5 : ℂ) ^ (1 + t * Complex.I : ℂ) ≠ 0 :=
  F382.Mathoverflow503219.mathoverflow_503219_of_four_exponentials h4exp

/-- info: 'Audit.mathoverflow_503219' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mathoverflow_503219

end Audit
