module

public import PolynomialDegreeGaps.Recurrence

/-! A finite criterion for a gap in the possible degrees. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset
open scoped fwdDiff

variable {N d l p H B : ℕ} {c : Seq} {P : ℂ[X]} {s : Finset ℕ}

/-- The coefficients of the forward difference of order d. -/
def weights (d : ℕ) (j : Fin (d+1)) : ℤ := (-1 : ℤ)^(d-j.val) * d.choose j.val

theorem weights_ne (j : Fin (d+1)) : weights d j ≠ 0 := by
  have hj := (Nat.choose_pos (Nat.le_of_lt_succ j.isLt)).ne'
  exact mul_ne_zero (pow_ne_zero _ (by decide)) (by exact_mod_cast hj)

theorem combine_weights (r : ℕ) (c : Seq) (t : ℕ) :
    combine (weights d) r c t = Δ_[r]^[d] c t := by
  rw [combine, fwdDiff_iter_eq_sum_shift, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [weights, zsmul_eq_mul, Int.cast_id, smul_eq_mul, Nat.mul_comm j.val r]

/-- For every choice of parameters clearing the window and height tests, the
interval [twice the delay, d times the base stride) is forbidden. -/
theorem finite_gap (hc : Samples N P c) (hP : P ≠ 0) (hb : Bounded N B c)
    (hs : size d l ≤ s.card) (hl : ∀ r ∈ s, Nat.Prime r ∧ p ≤ r ∧ r ≤ p+H)
    (hp : 0 < p) (hk : P.natDegree < d*p)
    (ht : threshold d l H (2^d*B) < p^(l+1))
    (hw : 2*delay d l H + p + d*(p+H) ≤ N+1) :
    P.natDegree < 2*delay d l H := by
  obtain ⟨h, hi, hh, hm⟩ := offsets hs fun r hr => (hl r hr).2
  let W := N - d*(p+H)
  have hw' : 2*delay d l H + p ≤ W+1 := by unfold W; omega
  have win (i : Grid d l) (t : ℕ) (ht : t ≤ W) : t + (p+h i)*d ≤ N := by
    have e := Nat.mul_le_mul_left d (Nat.add_le_add_left (hh i) p)
    rw [Nat.mul_comm (p+h i)]
    unfold W at ht
    omega
  have test (i : Grid d l) (t : ℕ) (ht : t ≤ W) :
      ((p+h i : ℕ) : ℤ) ∣ combine (weights d) (p+h i) c t := by
    rw [combine_weights]
    apply hc.stride_dvd (hl _ (hm i)).1 (win i t ht)
    rw [Nat.mul_comm]
    exact hk.trans_le (Nat.mul_le_mul_left d (Nat.le_add_right _ _))
  have bound (i : Grid d l) (t : ℕ) (ht : t ≤ W) :
      (combine (weights d) (p+h i) c t).natAbs ≤ 2^d*B := by
    rw [combine_weights]
    exact hb.diff (win i t ht)
  obtain ⟨hq, hqdeg, hz⟩ := short_recurrence hi hh hp weights_ne ht hw' test bound
  have dp := Nat.mul_le_mul_left d (Nat.le_add_right p H)
  refine lt_of_lt_of_le (transfer hc hP hq (by omega) ?_) hqdeg
  intro n hn
  exact hz _ (by omega)

end PolynomialDegreeGaps
