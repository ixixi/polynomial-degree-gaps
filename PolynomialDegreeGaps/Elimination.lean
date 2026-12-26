module

public import PolynomialDegreeGaps.Lift

/-! Double application of the adjugate. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset Matrix

variable {d l p H B W : ℕ} {h : Grid d l → ℕ}
    {z : Grid d l → Seq} {v : Fin (d+1) → Seq}

theorem Rows.stretch (rows : Rows h p W z v) (hh : ∀ i, h i ≤ H)
    (htop : ∀ j t, t + delay d l H ≤ W →
      applyMat (design h).adjugate z (j,Fin.last l) t = 0)
    (i : Grid d l) (n : ℕ) (hw : n + d*H + delay d l H ≤ W) :
    let A := design h
    let y := applyMat A.adjugate z
    applyMat A (fun j => act A.det (layer 0 v j)) i n =
    applyMat A ((p : ℤ) • y + raise y) i n := by
  let A := design h
  let y := applyMat A.adjugate z
  have hz : ∀ j : Fin (d+1), y (j, Fin.last l) (n + h i*j.val) = 0 := by
    intro j
    have e := Nat.mul_le_mul (hh i) (Nat.le_of_lt_succ j.isLt)
    rw [Nat.mul_comm H d] at e
    exact htop _ _ (by omega)
  dsimp only
  rw [applyMat_scalars]
  dsimp only
  have e : act A.det (applyMat A (layer 0 v) i) n = act A.det (((p:ℤ)+h i) • z i) n := by
    apply act_local
    intro a ha
    have hw' := ha.trans (det_cost hh).degree
    rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    exact rows i _ (by omega)
  change act A.det (applyMat A (layer 0 v) i) n = applyMat A ((p:ℤ) • y + raise y) i n
  rw [e, act_scale, Pi.smul_apply, zsmul_eq_mul, Int.cast_id, applyMat_linearity,
    Pi.add_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_id,
    design_raise _ _ _ _ hz]
  unfold y A
  rw [adj_right, add_mul]

theorem Rows.system (rows : Rows h p W z v) (hh : ∀ i, h i ≤ H)
    (htop : ∀ j t, t + delay d l H ≤ W →
      applyMat (design h).adjugate z (j,Fin.last l) t = 0)
    (i : Grid d l) (n : ℕ) (hw : n+2*delay d l H ≤ W) :
    let A := design h
    let y := applyMat A.adjugate z
    act (A.det^2) (layer 0 v i) n =
      p * act A.det (y i) n + act A.det (raise y i) n := by
  let A := design h
  let y := applyMat A.adjugate z
  have e := applyMat_local A.adjugate
    (applyMat A (fun j => act A.det (layer 0 v j))) (applyMat A ((p:ℤ) • y + raise y))
    i n (N := delay d l H - d*H)
    (fun j => Nat.le_sub_of_add_le (grid_delay hh i j)) (fun j t ht => by
      have h0 := grid_delay hh i j
      exact rows.stretch hh htop _ _ (by omega))
  rw [adj_left, adj_left] at e
  dsimp only [Pi.add_apply,Pi.smul_apply] at e
  dsimp only
  rw [sq, act_mul]
  rw [act_add_seq, Pi.add_apply, act_scale, Pi.smul_apply, zsmul_eq_mul, Int.cast_id] at e
  exact e

theorem Rows.eliminate (rows : Rows h p W z v) (hh : ∀ i, h i ≤ H) (hp : 0 < p)
    (hz : ∀ i t, t ≤ W → p*(z i t).natAbs ≤ B)
    (ht : threshold d l H B < p^(l+1)) (j : Fin (d+1)) (t : ℕ)
    (hw : t+2*delay d l H ≤ W) :
    act ((design h).det ^ 2) (v j) t = 0 := by
  let y := applyMat (design h).adjugate z
  have htop := rows.top_zero hh hp hz ht
  have hu : ∀ u, act (design h).det (y (j,u)) t = 0 := by
    intro u
    induction u using Fin.reverseInduction with
    | last =>
      apply act_local_zero
      intro a ha
      have h' := ha.trans (det_cost hh).degree
      exact htop _ _ (by omega)
    | cast u ih =>
      have e := rows.system hh htop (j,u.succ) t hw
      change act ((design h).det^2) (layer 0 v (j,u.succ)) t =
        p * act (design h).det (y (j,u.succ)) t + act (design h).det (raise y (j,u.succ)) t at e
      rw [ih, mul_zero, zero_add] at e
      have he : layer (0:Fin (l+1)) v (j,u.succ) = 0 := by simp [layer]
      have er : raise y (j,u.succ) = y (j,u.castSucc) := by simp [raise]
      rw [he, er] at e
      exact e.symm.trans (by simp [act])
  have e := rows.system hh htop (j,0) t hw
  change act ((design h).det^2) (layer 0 v (j,(0:Fin (l+1)))) t =
    p * act (design h).det (y (j,0)) t + act (design h).det (raise y (j,0)) t at e
  rw [hu 0, mul_zero, zero_add] at e
  simpa [layer, raise, act] using e

end PolynomialDegreeGaps
