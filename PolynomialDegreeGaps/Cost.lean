module

public import PolynomialDegreeGaps.Envelope

/-! Bounds for the shift length and amplification of a determinant. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset Matrix

/-- A shift requiring at most D extra places, with amplification at most M. -/
structure Cost (Q : ℤ[X]) (D M : ℕ) : Prop where
  degree : Q.natDegree ≤ D
  bound : ∀ (x : ℕ → ℤ) (t b : ℕ), (∀ j ≤ D, (x (t+j)).natAbs ≤ b) →
    (act Q x t).natAbs ≤ M*b

variable {P Q : ℤ[X]} {D D' M M' : ℕ} {I : Type*}

theorem Cost.neg (h : Cost P D M) : Cost (-P) D M where
  degree := by simpa using h.degree
  bound x t b w := by
    have he : act (-P) x = -act P x := by simp [act]
    rw [he, Pi.neg_apply, Int.natAbs_neg]
    exact h.bound _ _ _ w

theorem Cost.mul (h : Cost P D M) (h' : Cost Q D' M') :
    Cost (P*Q) (D+D') (M*M') where
  degree := natDegree_mul_le.trans (Nat.add_le_add h.degree h'.degree)
  bound x t b w := by
    rw [act_mul, Nat.mul_assoc]
    apply h.bound
    intro a ha
    apply h'.bound
    intro c hc
    rw [Nat.add_assoc]
    exact w _ (Nat.add_le_add ha hc)

theorem Cost.prod (s : Finset I) (r : I → ℤ[X]) (h : ∀ i ∈ s, Cost (r i) D M) :
    Cost (∏ i ∈ s, r i) (s.card * D) (M^s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, zero_mul, pow_zero]
    refine ⟨by simp, fun x t b w => ?_⟩
    simpa using w 0 le_rfl
  | @insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ', Nat.succ_mul, Nat.add_comm]
    exact (h a (mem_insert_self ..)).mul (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem Cost.sum (s : Finset I) (r : I → ℤ[X]) (h : ∀ i ∈ s, Cost (r i) D M) :
    Cost (∑ i ∈ s, r i) D (s.card*M) where
  degree := natDegree_sum_le_of_forall_le s r fun i hi => (h i hi).degree
  bound x t b w := by
    rw [act_sum, Finset.sum_apply]
    exact (Int.natAbs_sum_le _ _).trans ((sum_le_sum fun i hi =>
      (h i hi).bound x t b w).trans (by simp [mul_assoc]))

theorem Cost.mono {z : ℤ} {k : ℕ} (hk : k ≤ D) (hz : z.natAbs ≤ M) :
    Cost (X ^ k * C z) D M where
  degree := natDegree_mul_le.trans (by simpa)
  bound x t b w := by
    rw [act_mul, act_C, act_X_pow, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, Int.natAbs_mul]
    exact Nat.mul_le_mul hz (w _ hk)

variable [DecidableEq I] [Fintype I]

theorem Cost.det (A : Matrix I I ℤ[X]) (h : ∀ i j, Cost (A i j) D M) :
    Cost A.det (Fintype.card I * D) ((Fintype.card I).factorial * M^(Fintype.card I)) := by
  rw [Matrix.det_apply, ← Fintype.card_perm, ← card_univ]
  apply Cost.sum
  intro σ _
  have t := Cost.prod univ (fun i => A (σ i) i) fun _ _ => h ..
  rw [card_univ] at t
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa [hs] using t
  · simpa [hs, Units.smul_def] using t.neg

theorem Cost.adj (A : Matrix I I ℤ[X]) (h : ∀ i j, Cost (A i j) D M)
    (hp : 0 < M) (i j : I) :
    Cost (A.adjugate i j) (Fintype.card I * D)
      ((Fintype.card I).factorial * M^(Fintype.card I)) := by
  rw [Matrix.adjugate_apply]
  apply Cost.det
  intro a b
  rw [Matrix.updateRow_apply, Pi.single_apply]
  split
  · split
    · simpa using (Cost.mono (k := 0) (z := 1) (D := D) (M := M) (Nat.zero_le _) hp)
    · simpa using (Cost.mono (k := 0) (z := 0) (D := D) (M := M) (Nat.zero_le _)
        (by simp))
  · exact h a b

abbrev size (d l : ℕ) := (l+1)*(d+1)
abbrev delay (d l H : ℕ) := size d l * d * H
abbrev amp (d l H : ℕ) := (size d l).factorial * ((1+H)^l)^size d l

theorem grid_card {d l : ℕ} : Fintype.card (Grid d l) = size d l := by
  simp [Grid,size,Nat.mul_comm]

variable {d l H : ℕ} {h : Grid d l → ℕ}

theorem entry_cost (hh : ∀ i, h i ≤ H) (i j : Grid d l) :
    Cost (design h i j) (d*H) ((1+H)^l) := by
  apply Cost.mono
  · rw [Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.le_of_lt_succ j.1.isLt) (hh i)
  · rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact (Nat.pow_le_pow_left ((hh i).trans (Nat.le_add_left H 1)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ j.2.isLt))

theorem det_cost (hh : ∀ i, h i ≤ H) :
    Cost (design h).det (delay d l H) (amp d l H) := by
  simpa only [grid_card, ← Nat.mul_assoc, delay, amp] using Cost.det _ (entry_cost hh)

theorem adj_cost (hh : ∀ i, h i ≤ H) (i j : Grid d l) :
    Cost ((design h).adjugate i j) (delay d l H) (amp d l H) := by
  simpa only [grid_card, ← Nat.mul_assoc, delay, amp] using
    Cost.adj _ (entry_cost hh) (Nat.pow_pos (by omega)) i j

end PolynomialDegreeGaps
