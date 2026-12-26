module

public import PolynomialDegreeGaps.Progressions

/-! Complex annihilators dividing a power of a stride difference. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset
open scoped fwdDiff

variable {s N m : ℕ} {c : Seq} {H : ℂ[X]}

/-- A recurrence holds at every position where the whole stencil fits. -/
def Kills (N : ℕ) (H : ℂ[X]) (c : Seq) : Prop :=
  ∀ i, i + H.natDegree ≤ N →
    ∑ j ∈ range (H.natDegree+1), H.coeff j * (c (i+j) : ℂ) = 0

theorem eval_shift (F : ℂ[X]) (x : ℕ → ℂ) (i : ℕ) :
    aeval (shift ℂ) F x i =
      ∑ j ∈ range (F.natDegree+1), F.coeff j * x (i+j) := by
  conv => lhs; rw [F.as_sum_range_C_mul_X_pow]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [map_mul, aeval_C, aeval_X_pow, Module.End.mul_apply,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, shift_pow]

/-- No extension of the original complex recurrence beyond the window is required. -/
theorem Kills.vanish (hz : Kills N H c) (hs : 0 < s)
    (hd : H ∣ (X^s-1)^m) : Vanishes s m N c := by
  have e : (X^s-1 : ℂ[X]).natDegree = s := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [hs]), natDegree_X_pow]
  have hn : (X^s-1 : ℂ[X]) ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at e
    omega
  obtain ⟨F,hF⟩ := hd
  have hne : H * F ≠ 0 := by rw [← hF]; exact pow_ne_zero m hn
  have hdg : H.natDegree + F.natDegree = s*m := by
    rw [← natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
      ← hF, natDegree_pow, e, Nat.mul_comm]
  intro i hi
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_zero, cast_diff, ← eval_diff, hF, mul_comm, map_mul,
    Module.End.mul_apply, eval_shift]
  apply sum_eq_zero
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [eval_shift]
  exact mul_eq_zero_of_right _ (hz _ (by omega))

end PolynomialDegreeGaps
