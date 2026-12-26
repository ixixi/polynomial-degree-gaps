module

public import PolynomialDegreeGaps.Grid

/-! A small integral vector loses its highest block. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset Matrix

variable {d l p H B W : ℕ} {h : Grid d l → ℕ}
    {z : Grid d l → Seq} {v : Fin (d+1) → Seq}

/-- The row equations need only hold through the last common position W. -/
def Rows (h : Grid d l → ℕ) (p W : ℕ) (z : Grid d l → Seq) (v : Fin (d+1) → Seq) : Prop :=
  ∀ i t, t ≤ W → applyMat (design h) (layer 0 v) i t = ((p : ℤ) + h i) * z i t

def twist (h : Grid d l → ℕ) (u : ℕ) (z : Grid d l → Seq) (i : Grid d l) : Seq :=
  ((h i : ℤ)^u) • z i

theorem twist_val (i : Grid d l) (u t : ℕ) :
    twist h u z i t = (h i : ℤ)^u * z i t := by
  rw [twist, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]

theorem Rows.step (rows : Rows h p W z v) (u : Fin (l+1)) (i : Grid d l)
    (t : ℕ) (ht : t ≤ W) :
    applyMat (design h) (layer u v) i t =
      ((p : ℤ) • twist h u.val z + twist h (u.val + 1) z) i t := by
  have e := rows i t ht
  rw [design_layer, Fin.val_zero, pow_zero, one_mul] at e
  rw [design_layer, e, Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply,
    twist_val, twist_val, zsmul_eq_mul, Int.cast_id]
  ring

theorem Rows.iter (rows : Rows h p W z v) (hh : ∀ i, h i ≤ H)
    (j : Fin (d+1)) {t : ℕ} (hw : t + delay d l H ≤ W) (u : ℕ) (hu : u ≤ l) :
    applyMat (design h).adjugate (twist h u z) (j,Fin.last l) t =
      (-(p:ℤ))^u * applyMat (design h).adjugate z (j,Fin.last l) t := by
  induction u with
  | zero =>
    have e : twist h 0 z = z := by funext i; simp [twist]
    rw [e, pow_zero, one_mul]
  | succ u ih =>
    let r : Fin (l+1) := ⟨u,by omega⟩
    have e := applyMat_local (design h).adjugate
      (applyMat (design h) (layer r v)) ((p:ℤ) • twist h u z + twist h (u+1) z)
      (j,Fin.last l) t (N := delay d l H) (fun i => (adj_cost hh _ _).degree)
      (fun i a ha => rows.step r i _ (by omega))
    have hn : Fin.last l ≠ r := by
      intro hn
      have := congrArg Fin.val hn
      simp [r] at this
      omega
    have en : layer r v (j,Fin.last l) = 0 := by simp [layer,hn]
    rw [adj_left] at e
    dsimp only at e
    rw [en, applyMat_linearity, Pi.add_apply, Pi.smul_apply, Pi.add_apply,
      Pi.smul_apply, zsmul_eq_mul, Int.cast_id, ih (by omega)] at e
    have ez : act (design h).det (0:Seq) = 0 := by simp [act]
    rw [ez,Pi.zero_apply] at e
    rw [pow_succ', neg_mul, neg_mul, mul_assoc]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e.symm)

abbrev threshold (d l H B : ℕ) :=
  size d l * (size d l).factorial * (1+H)^(l*(size d l+1)) * B

theorem lift_estimate (hh : ∀ i, h i ≤ H) (hp : 0 < p)
    (hz : ∀ i t, t ≤ W → p*(z i t).natAbs ≤ B)
    (j : Grid d l) (t : ℕ) (hw : t + delay d l H ≤ W) :
    p * (applyMat (design h).adjugate (twist h l z) j t).natAbs ≤ threshold d l H B := by
  let b := (1+H)^l * (B / p)
  have hb : ∀ i a, a ≤ delay d l H → (twist h l z i (t+a)).natAbs ≤ b := by
    intro i a ha
    rw [twist_val, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    refine Nat.mul_le_mul (Nat.pow_le_pow_left ((hh i).trans (Nat.le_add_left H 1)) l) ?_
    exact (Nat.le_div_iff_mul_le hp).mpr (by rw [Nat.mul_comm]; exact hz i _ (by omega))
  rw [applyMat, Finset.sum_apply]
  apply (Nat.mul_le_mul_left p (Int.natAbs_sum_le _ _)).trans
  apply (Nat.mul_le_mul_left p
    (sum_le_card_nsmul _ _ (amp d l H * b)
      (fun i _ => (adj_cost hh j i).bound _ _ _ (hb i)))).trans
  rw [card_univ, grid_card, smul_eq_mul]
  calc
    _ = size d l * (size d l).factorial * (1+H)^(l*(size d l+1)) *
        ((B / p) * p) := by
      unfold amp b
      rw [pow_mul, pow_succ]
      ring
    _ ≤ _ := by
      unfold threshold
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

theorem Rows.top_zero (rows : Rows h p W z v) (hh : ∀ i, h i ≤ H) (hp : 0 < p)
    (hz : ∀ i t, t ≤ W → p*(z i t).natAbs ≤ B)
    (ht : threshold d l H B < p^(l+1)) (j : Fin (d+1)) (t : ℕ)
    (hw : t+delay d l H ≤ W) :
    applyMat (design h).adjugate z (j,Fin.last l) t = 0 := by
  have hb := (lift_estimate hh hp hz (j,Fin.last l) t hw).trans_lt ht
  rw [rows.iter hh j hw l le_rfl, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_natCast, ← Nat.mul_assoc, ← Nat.pow_succ'] at hb
  by_contra he
  exact hb.not_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr he))

end PolynomialDegreeGaps
