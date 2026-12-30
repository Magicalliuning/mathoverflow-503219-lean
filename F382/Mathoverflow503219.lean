module

public import F382.UpstreamExp
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

/-!
# Mathoverflow 503219 from the Four Exponentials Conjecture

Matches `FormalConjectures/Mathoverflow/503219.lean` (`Mathoverflow503219.mathoverflow_503219`)
verbatim: `∀ t : ℝ, 1 / 2 ^ (1 + t * I) + 1 / 3 ^ (1 + t * I) + 1 / 5 ^ (1 + t * I) ≠ 0`.
-/

@[expose] public section

namespace F382.Mathoverflow503219

open Complex Polynomial

private lemma cpow_of_pos_nat (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((n : ℂ) ^ s) = Complex.exp (s * (Real.log n : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne')]
  congr 1
  rw [mul_comm, ← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]

private lemma isAlgebraic_of_quad_rat (z : ℂ) (a b c : ℚ) (ha : a ≠ 0)
    (h : (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) :
    IsAlgebraic ℚ z := by
  refine ⟨C a * X ^ 2 + C b * X + C c, ?_, ?_⟩
  · intro hp
    have hcoeff := congrArg (fun p : ℚ[X] => p.coeff 2) hp
    simp [coeff_X_pow] at hcoeff
    exact ha hcoeff
  · simpa [map_add, map_mul, map_pow, aeval_C, aeval_X] using h

private lemma linearIndependent_log_three_halves_five_halves :
    LinearIndependent ℚ ![(Real.log (3 / 2 : ℝ) : ℂ), (Real.log (5 / 2 : ℝ) : ℂ)] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hreal : (g 0 : ℝ) * Real.log (3 / 2 : ℝ) + (g 1 : ℝ) * Real.log (5 / 2 : ℝ) = 0 := by
    have h0 : ((g 0 : ℂ) * (Real.log (3 / 2 : ℝ) : ℂ) +
        (g 1 : ℂ) * (Real.log (5 / 2 : ℝ) : ℂ)) = 0 := by
      simpa [Fin.sum_univ_two, Algebra.smul_def] using hg
    have hre := congrArg Complex.re h0
    simpa using hre
  let d : ℕ := (g 0).den * (g 1).den
  have hd : (0 : ℝ) < (d : ℝ) := by positivity
  let a : ℤ := (g 0).num * ((g 1).den : ℤ)
  let b : ℤ := (g 1).num * ((g 0).den : ℤ)
  have ha_eq : (a : ℝ) = (d : ℝ) * (g 0 : ℝ) := by
    simp only [a, d, Rat.cast_def]
    push_cast
    have h0 : ((g 0).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 0).den_nz
    field_simp [h0]
  have hb_eq : (b : ℝ) = (d : ℝ) * (g 1 : ℝ) := by
    simp only [b, d, Rat.cast_def]
    push_cast
    have h1 : ((g 1).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g 1).den_nz
    field_simp [h1]
  have hlog : (a : ℝ) * Real.log (3 / 2 : ℝ) + (b : ℝ) * Real.log (5 / 2 : ℝ) = 0 := by
    rw [ha_eq, hb_eq]
    linear_combination (d : ℝ) * hreal
  have hexp : ((3 / 2 : ℝ) ^ a) * ((5 / 2 : ℝ) ^ b) = 1 := by
    have h32 : (0 : ℝ) < 3 / 2 := by norm_num
    have h52 : (0 : ℝ) < 5 / 2 := by norm_num
    have h1 := congrArg Real.exp hlog
    rw [Real.exp_zero, Real.exp_add, mul_comm (a : ℝ), mul_comm (b : ℝ),
      ← Real.rpow_def_of_pos h32, ← Real.rpow_def_of_pos h52,
      Real.rpow_intCast, Real.rpow_intCast] at h1
    exact h1
  have hq : ((3 / 2 : ℚ) ^ a) * ((5 / 2 : ℚ) ^ b) = 1 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hexp
  have ha0 : a = 0 := by
    have hv := congrArg (padicValRat 3) hq
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [padicValRat.mul (zpow_ne_zero a (by norm_num)) (zpow_ne_zero b (by norm_num)),
      padicValRat.zpow (3 / 2 : ℚ), padicValRat.zpow (5 / 2 : ℚ),
      padicValRat.div (by norm_num) (by norm_num),
      padicValRat.div (by norm_num) (by norm_num),
      padicValRat.one] at hv
    have h33 : padicValRat 3 3 = 1 := by
      simpa using padicValRat.self (p := 3) (by decide)
    have h32 : padicValRat 3 2 = 0 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (by decide)]; rfl
    have h35 : padicValRat 3 5 = 0 := by
      rw [show (5 : ℚ) = ((5 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (by decide)]; rfl
    rw [h33, h32, h35] at hv
    omega
  have hb0 : b = 0 := by
    rw [ha0, zpow_zero, one_mul] at hq
    have hv := congrArg (padicValRat 5) hq
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [padicValRat.zpow (5 / 2 : ℚ),
      padicValRat.div (by norm_num) (by norm_num),
      padicValRat.one] at hv
    have h55 : padicValRat 5 5 = 1 := by
      simpa using padicValRat.self (p := 5) (by decide)
    have h52 : padicValRat 5 2 = 0 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.of_nat,
        padicValNat.eq_zero_of_not_dvd (by decide)]; rfl
    rw [h55, h52] at hv
    omega
  intro i
  fin_cases i
  · have hmul : (d : ℝ) * (g 0 : ℝ) = 0 := by rw [← ha_eq, ha0, Int.cast_zero]
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd.ne')
  · have hmul : (d : ℝ) * (g 1 : ℝ) = 0 := by rw [← hb_eq, hb0, Int.cast_zero]
    exact Rat.cast_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd.ne')

/-- Resolution of `Mathoverflow503219.mathoverflow_503219` from the Four Exponentials Conjecture. -/
theorem mathoverflow_503219_of_four_exponentials
    (h4exp : F382.Upstream.FourExponentialsStatement) :
    ∀ t : ℝ, 1 / (2 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (3 : ℂ) ^ (1 + t * Complex.I : ℂ) +
      1 / (5 : ℂ) ^ (1 + t * Complex.I : ℂ) ≠ 0 := by
  intro t hzero
  by_cases ht : t = 0
  · subst ht
    simp at hzero
    norm_num at hzero
  let s : ℂ := 1 + (t : ℂ) * Complex.I
  let z : ℂ := Complex.exp ((-(t : ℂ) * Complex.I) * (Real.log (3 / 2 : ℝ) : ℂ))
  let w : ℂ := Complex.exp ((-(t : ℂ) * Complex.I) * (Real.log (5 / 2 : ℝ) : ℂ))
  have h2eq : (2 : ℂ) ^ s = Complex.exp (s * (Real.log (2 : ℕ) : ℂ)) :=
    by simpa using cpow_of_pos_nat 2 (by norm_num) s
  have h3eq : (3 : ℂ) ^ s = Complex.exp (s * (Real.log (3 : ℕ) : ℂ)) :=
    by simpa using cpow_of_pos_nat 3 (by norm_num) s
  have h5eq : (5 : ℂ) ^ s = Complex.exp (s * (Real.log (5 : ℕ) : ℂ)) :=
    by simpa using cpow_of_pos_nat 5 (by norm_num) s
  have h2ne : (2 : ℂ) ^ s ≠ 0 := by rw [h2eq]; exact Complex.exp_ne_zero _
  have h3ne : (3 : ℂ) ^ s ≠ 0 := by rw [h3eq]; exact Complex.exp_ne_zero _
  have h5ne : (5 : ℂ) ^ s ≠ 0 := by rw [h5eq]; exact Complex.exp_ne_zero _
  have h23 : (2 : ℂ) ^ s / (3 : ℂ) ^ s = (2 / 3 : ℂ) * z := by
    rw [h2eq, h3eq, ← Complex.exp_sub]
    have hlog : (Real.log (3 / 2 : ℝ) : ℂ) = (Real.log (3 : ℕ) : ℂ) - (Real.log (2 : ℕ) : ℂ) := by
      push_cast
      rw [← Complex.ofReal_sub, Real.log_div (by norm_num) (by norm_num)]
    have hratio : Complex.exp ((Real.log (2 : ℕ) : ℂ) - (Real.log (3 : ℕ) : ℂ)) = (2 / 3 : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, Real.exp_sub,
        Real.exp_log (by norm_num : (0 : ℝ) < (2 : ℕ)),
        Real.exp_log (by norm_num : (0 : ℝ) < (3 : ℕ))]
      push_cast; rfl
    rw [← hratio, ← Complex.exp_add]
    congr 1
    simp only [s, hlog]
    ring
  have h25 : (2 : ℂ) ^ s / (5 : ℂ) ^ s = (2 / 5 : ℂ) * w := by
    rw [h2eq, h5eq, ← Complex.exp_sub]
    have hlog : (Real.log (5 / 2 : ℝ) : ℂ) = (Real.log (5 : ℕ) : ℂ) - (Real.log (2 : ℕ) : ℂ) := by
      push_cast
      rw [← Complex.ofReal_sub, Real.log_div (by norm_num) (by norm_num)]
    have hratio : Complex.exp ((Real.log (2 : ℕ) : ℂ) - (Real.log (5 : ℕ) : ℂ)) = (2 / 5 : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_exp, Real.exp_sub,
        Real.exp_log (by norm_num : (0 : ℝ) < (2 : ℕ)),
        Real.exp_log (by norm_num : (0 : ℝ) < (5 : ℕ))]
      push_cast; rfl
    rw [← hratio, ← Complex.exp_add]
    congr 1
    simp only [s, hlog]
    ring
  have hlin_zw : 1 + (2 / 3 : ℂ) * z + (2 / 5 : ℂ) * w = 0 := by
    have hm := congrArg (fun u : ℂ => (2 : ℂ) ^ s * u) hzero
    simp only [mul_add, mul_one_div, mul_zero] at hm
    rw [div_self h2ne, h23, h25] at hm
    exact hm
  have hz_unit : z * starRingEnd ℂ z = 1 := by
    simp only [z, ← Complex.exp_conj, ← Complex.exp_add]
    have : (-(t : ℂ) * Complex.I) * (Real.log (3 / 2 : ℝ) : ℂ) +
        starRingEnd ℂ ((-(t : ℂ) * Complex.I) * (Real.log (3 / 2 : ℝ) : ℂ)) = 0 := by
      simp [Complex.conj_ofReal, Complex.conj_I]
    rw [this, Complex.exp_zero]
  have hw_unit : w * starRingEnd ℂ w = 1 := by
    simp only [w, ← Complex.exp_conj, ← Complex.exp_add]
    have : (-(t : ℂ) * Complex.I) * (Real.log (5 / 2 : ℝ) : ℂ) +
        starRingEnd ℂ ((-(t : ℂ) * Complex.I) * (Real.log (5 / 2 : ℝ) : ℂ)) = 0 := by
      simp [Complex.conj_ofReal, Complex.conj_I]
    rw [this, Complex.exp_zero]
  have hlin_conj : 1 + (2 / 3 : ℂ) * starRingEnd ℂ z + (2 / 5 : ℂ) * starRingEnd ℂ w = 0 := by
    have hc := congrArg (starRingEnd ℂ) hlin_zw
    simpa [map_add, map_mul, map_div₀, map_one, map_ofNat] using hc
  have hz_quad : ((150 : ℚ) : ℂ) * z ^ 2 + ((289 : ℚ) : ℂ) * z + ((150 : ℚ) : ℂ) = 0 := by
    have h1 : (2 / 5 : ℂ) * w = -(1 + (2 / 3 : ℂ) * z) := by linear_combination hlin_zw
    have h2 : (2 / 5 : ℂ) * starRingEnd ℂ w = -(1 + (2 / 3 : ℂ) * starRingEnd ℂ z) := by
      linear_combination hlin_conj
    have hprod : ((2 / 5 : ℂ) * w) * ((2 / 5 : ℂ) * starRingEnd ℂ w) =
        (-(1 + (2 / 3 : ℂ) * z)) * (-(1 + (2 / 3 : ℂ) * starRingEnd ℂ z)) := by rw [h1, h2]
    push_cast
    linear_combination -225 * z * hprod + 36 * z * hw_unit - 100 * z * hz_unit - 150 * hz_unit
  have hw_quad : ((90 : ℚ) : ℂ) * w ^ 2 + ((161 : ℚ) : ℂ) * w + ((90 : ℚ) : ℂ) = 0 := by
    have h1 : (2 / 3 : ℂ) * z = -(1 + (2 / 5 : ℂ) * w) := by linear_combination hlin_zw
    have h2 : (2 / 3 : ℂ) * starRingEnd ℂ z = -(1 + (2 / 5 : ℂ) * starRingEnd ℂ w) := by
      linear_combination hlin_conj
    have hprod : ((2 / 3 : ℂ) * z) * ((2 / 3 : ℂ) * starRingEnd ℂ z) =
        (-(1 + (2 / 5 : ℂ) * w)) * (-(1 + (2 / 5 : ℂ) * starRingEnd ℂ w)) := by rw [h1, h2]
    push_cast
    linear_combination -225 * w * hprod + 100 * w * hz_unit - 36 * w * hw_unit - 90 * hw_unit
  have hz_alg : IsAlgebraic ℚ z := isAlgebraic_of_quad_rat z 150 289 150 (by norm_num) hz_quad
  have hw_alg : IsAlgebraic ℚ w := isAlgebraic_of_quad_rat w 90 161 90 (by norm_num) hw_quad
  let x : Fin 2 → ℂ := ![1, -(t : ℂ) * Complex.I]
  let y : Fin 2 → ℂ := ![(Real.log (3 / 2 : ℝ) : ℂ), (Real.log (5 / 2 : ℝ) : ℂ)]
  have hx : LinearIndependent ℚ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : (g 0 : ℂ) + (g 1 : ℂ) * (-(t : ℂ) * Complex.I) = 0 := by
      simpa [x, Fin.sum_univ_two, Algebra.smul_def] using hg
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    have hg0 : g 0 = 0 := hre
    have hg1 : g 1 = 0 := him.resolve_right ht
    fin_cases i <;> assumption
  obtain ⟨i, j, htr⟩ := h4exp x y hx linearIndependent_log_three_halves_five_halves
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one] at htr
  · apply htr
    have h32 : Complex.exp (x 0 * y 0) = ((3 / 2 : ℚ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, one_mul, ← Complex.ofReal_exp,
        Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
      push_cast; rfl
    rw [h32]; exact isAlgebraic_algebraMap (3 / 2 : ℚ)
  · apply htr
    have h52 : Complex.exp (x 0 * y 1) = ((5 / 2 : ℚ) : ℂ) := by
      simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
        ← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 2)]
      push_cast; rfl
    rw [h52]; exact isAlgebraic_algebraMap (5 / 2 : ℚ)
  · exact htr hz_alg
  · exact htr hw_alg

end F382.Mathoverflow503219
