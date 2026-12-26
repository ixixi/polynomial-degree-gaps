module

public import PolynomialDegreeGaps.Cost

/-! Matrix action and the shift between successive blocks. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset Matrix

variable {I : Type*} [Fintype I] {N d l H : ℕ} {h : Grid d l → ℕ}

abbrev Seq := ℕ → ℤ

theorem act_add_seq (P : ℤ[X]) (x y : Seq) : act P (x+y) = act P x + act P y := by
  simp [act]

theorem act_scale (P : ℤ[X]) (c : ℤ) (x : Seq) : act P (c • x) = c • act P x := by
  unfold act
  rw [map_smul]

theorem act_over_sum (P : ℤ[X]) (x : I → Seq) :
    act P (∑ j, x j) = ∑ j, act P (x j) := by simp [act]

noncomputable def applyMat (M : Matrix I I ℤ[X]) (x : I → Seq) (i : I) : Seq :=
  ∑ j, act (M i j) (x j)

theorem applyMat_mul (M R : Matrix I I ℤ[X]) (x : I → Seq) :
    applyMat M (applyMat R x) = applyMat (M*R) x := by
  funext i
  simp only [applyMat, Matrix.mul_apply, act_over_sum, act_sum, act_mul]
  exact sum_comm

theorem applyMat_linearity (M : Matrix I I ℤ[X]) (x y : I → Seq) (p : ℤ) :
    applyMat M (p • x + y) = p • applyMat M x + applyMat M y := by
  funext i
  simp only [applyMat, Pi.add_apply, Pi.smul_apply, act_add_seq, act_scale,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem applyMat_scalars (M : Matrix I I ℤ[X]) (x : I → Seq) (Q : ℤ[X]) :
    applyMat M (fun j => act Q (x j)) = fun i => act Q (applyMat M x i) := by
  funext i
  simp only [applyMat, act_over_sum, ← act_mul]
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

theorem applyMat_local (M : Matrix I I ℤ[X]) (x y : I → Seq) (i : I) (n : ℕ)
    (hd : ∀ j, (M i j).natDegree ≤ N)
    (he : ∀ j t, t ≤ N → x j (n+t) = y j (n+t)) :
    applyMat M x i n = applyMat M y i n := by
  rw [applyMat, applyMat, Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun j _ => act_local _ fun t ht => he j t (ht.trans (hd _))

variable [DecidableEq I]

theorem applyMat_diag (Q : ℤ[X]) (x : I → Seq) :
    applyMat (Q • (1 : Matrix I I ℤ[X])) x = fun i => act Q (x i) := by
  funext i
  rw [applyMat, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem adj_left (M : Matrix I I ℤ[X]) (x : I → Seq) :
    applyMat M.adjugate (applyMat M x) = fun i => act M.det (x i) := by
  rw [applyMat_mul, Matrix.adjugate_mul, applyMat_diag]

theorem adj_right (M : Matrix I I ℤ[X]) (x : I → Seq) :
    applyMat M (applyMat M.adjugate x) = fun i => act M.det (x i) := by
  rw [applyMat_mul, Matrix.mul_adjugate, applyMat_diag]

/-- The replaced row costs no shifts. -/
theorem adj_delay (M : Matrix I I ℤ[X]) (hd : ∀ i j, (M i j).natDegree ≤ N) (i j : I) :
    (M.adjugate i j).natDegree + N ≤ Fintype.card I * N := by
  let V := M.updateRow j (Pi.single i 1)
  rw [adjugate_apply, det_apply]
  have hl : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  suffices h : (∑ σ, Equiv.Perm.sign σ • ∏ a, V (σ a) a).natDegree ≤ (Fintype.card I-1)*N by
    rw [Nat.sub_mul, Nat.one_mul] at h
    have e := Nat.mul_le_mul_right N hl
    rw [Nat.one_mul] at e
    exact (Nat.add_le_add_right h _).trans (by omega)
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le ..).trans
  apply (natDegree_prod_le ..).trans
  rw [← sum_erase_add _ _ (mem_univ (σ.symm j))]
  have hz : (V (σ (σ.symm j)) (σ.symm j)).natDegree = 0 := by
    simp only [V, Equiv.apply_symm_apply, Matrix.updateRow_apply, ↓reduceIte, Pi.single_apply]
    split <;> simp
  rw [hz, Nat.add_zero]
  refine (sum_le_card_nsmul _ _ N ?_).trans (by simp)
  intro a ha
  have he : σ a ≠ j := fun e => (mem_erase.mp ha).1 (σ.eq_symm_apply.mpr e)
  simpa [V, Matrix.updateRow_apply, he] using hd (σ a) a

theorem grid_delay (hh : ∀ i, h i ≤ H) (i j : Grid d l) :
    ((design h).adjugate i j).natDegree + d*H ≤ delay d l H := by
  simpa only [grid_card, delay, ← Nat.mul_assoc] using
    adj_delay _ (fun i j => (entry_cost hh i j).degree) i j

/-- Put a given vector in block u and fill the other blocks with zero. -/
def layer {d l : ℕ} (u : Fin (l+1)) (v : Fin (d+1) → Seq) (j : Grid d l) : Seq :=
  if j.2 = u then v j.1 else 0

theorem design_action (h : Grid d l → ℕ) (x : Grid d l → Seq) (i : Grid d l) (t : ℕ) :
    applyMat (design h) x i t =
    ∑ j : Fin (d+1), ∑ u : Fin (l+1), (h i : ℤ)^u.val * x (j,u) (t+h i*j.val) := by
  simp only [applyMat, design, Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_apply,
      act_mul, act_C, act_X_pow, Pi.smul_apply]
  simp

theorem design_layer (h : Grid d l → ℕ) (u : Fin (l+1)) (v : Fin (d+1) → Seq)
    (i : Grid d l) (t : ℕ) :
    applyMat (design h) (layer u v) i t =
    (h i : ℤ)^u.val * ∑ j : Fin (d+1), v j (t+h i*j.val) := by
  rw [design_action, Finset.mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [sum_eq_single u]
    · simp [layer]
    · intro b _ hb
      simp [layer, hb]
    · simp

/-- Multiply by h on the design side, shifting blocks up on the vector side. -/
def raise (x : Grid d l → Seq) (i : Grid d l) : Seq :=
  Fin.cases (0 : Seq) (fun u => x (i.1, u.castSucc)) i.2

theorem design_raise (h : Grid d l → ℕ) (x : Grid d l → Seq) (i : Grid d l) (t : ℕ)
    (hz : ∀ j, x (j, Fin.last l) (t+h i*j.val) = 0) :
    applyMat (design h) (raise x) i t = (h i : ℤ) * applyMat (design h) x i t := by
  rw [design_action, design_action, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun u : Fin (l+1) =>
    (h i : ℤ)^u.val * x (j,u) (t+h i*j.val))]
  simp [raise, hz j, Finset.mul_sum, pow_succ', mul_assoc]

end PolynomialDegreeGaps
