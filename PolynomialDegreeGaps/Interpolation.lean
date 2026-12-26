module

public import PolynomialDegreeGaps.Transfer
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! Sharp examples and interpolation of a finite word. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset
open scoped fwdDiff
noncomputable section

variable {N k i : ℕ} {c : ℕ → ℤ} {P : ℂ[X]}

/-- The normalized falling factorial, including the constant for k = 0. -/
def binomial (k : ℕ) : ℂ[X] := C ((k.factorial : ℂ)⁻¹) * descPochhammer ℂ k

theorem binomial_degree (k : ℕ) : (binomial k).natDegree = k := by
  rw [binomial, natDegree_C_mul (by simp [Nat.factorial_ne_zero]), descPochhammer_natDegree]

theorem binomial_samples (N k : ℕ) :
    Samples N (binomial k) (fun j => (j.choose k : ℤ)) := by
  intro j _
  rw [binomial, eval_mul, eval_C, Int.cast_natCast,
    Nat.cast_choose_eq_descPochhammer_div, div_eq_inv_mul]

theorem binomial_ne (k : ℕ) : binomial k ≠ 0 := by
  have e := binomial_samples k k k le_rfl
  intro hz
  simp [hz] at e

theorem binomial_bound (N k : ℕ) :
    Bounded N (N^k) (fun j => (j.choose k : ℤ)) := by
  intro j hj
  rw [Int.natAbs_natCast]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hj _)

/-- Evaluate the Newton series only through the last available difference. -/
def newton (N : ℕ) (c : ℕ → ℤ) : ℂ[X] :=
  ∑ j ∈ range (N+1), C ((Δ_[1]^[j] c 0 : ℤ) : ℂ) * binomial j

theorem newton_samples (N : ℕ) (c : ℕ → ℤ) : Samples N (newton N c) c := by
  intro i hi
  rw [newton, eval_finsetSum]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hi)) (by
    intro j _ hj
    have e := Nat.choose_eq_zero_of_lt (show i < j by simp at hj; omega)
    rw [eval_mul, binomial_samples i j i le_rfl]
    simp [e])]
  have he := congrArg (fun z : ℤ => (z : ℂ)) (shift_eq_sum_fwdDiff_iter 1 c i 0)
  simp only [smul_eq_mul, mul_one, zero_add, Int.cast_sum] at he
  refine Eq.trans ?_ he.symm
  apply sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, binomial_samples i j i le_rfl, nsmul_eq_mul,
    Int.cast_mul, mul_comm]

/-- An assertion about a finite word, including both endpoints. -/
def Vanishes (h d N : ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ i, i+h*d ≤ N → Δ_[h]^[d] c i = 0

theorem Vanishes.higher {m : ℕ} (hz : Vanishes 1 m N c) (hk : m ≤ k) (hi : i+k ≤ N) :
    Δ_[1]^[k] c i = 0 := by
  rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply, ← act_diff]
  apply act_local_zero
  intro j hj
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hj
  exact hz _ (by rw [Nat.one_mul]; omega)

theorem newton_degree (hz : Vanishes 1 (k+1) N c) : (newton N c).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  by_cases hj' : j ≤ k
  · exact (natDegree_C_mul_le _ _).trans ((binomial_degree _).le.trans hj')
  · rw [hz.higher (show k+1 ≤ j by omega) (by simpa using hj)]
    simp

theorem Samples.vanish (hc : Samples N P c) (hk : P.natDegree ≤ k) :
    Vanishes 1 (k+1) N c := by
  intro i hi
  rw [Nat.one_mul] at hi
  apply Int.cast_injective (α := ℂ)
  rw [hc.eval_step hi,
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (Nat.lt_succ_of_le hk)]
  simp

end
end PolynomialDegreeGaps
