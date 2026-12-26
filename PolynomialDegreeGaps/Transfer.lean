module

public import PolynomialDegreeGaps.Window
public import Mathlib.Algebra.Polynomial.Div

/-! A short finite recurrence forces small degree. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset
open scoped fwdDiff

variable {G : Type*} [AddCommGroup G] {k N B : ℕ}

/-- Integer shift symbol. -/
noncomputable def act (Q : ℤ[X]) (x : ℕ → G) : ℕ → G :=
  aeval (fwdDiff_aux.shiftₗ ℕ G 1) Q x

@[simp] theorem act_zero (x : ℕ → G) : act 0 x = 0 := by simp [act]

@[simp] theorem act_one (x : ℕ → G) : act 1 x = x := by simp [act]

@[simp] theorem act_C (z : ℤ) (x : ℕ → G) : act (C z) x = z • x := by
  unfold act
  rw [aeval_C, algebraMap_int_eq, Int.coe_castRingHom, Module.End.intCast_apply]

@[simp] theorem act_X_pow (n : ℕ) (x : ℕ → G) (i : ℕ) :
    act (X^n) x i = x (i+n) := by
  unfold act
  rw [aeval_X_pow, fwdDiff_aux.shiftₗ_pow_apply]
  simp

theorem act_mul (P Q : ℤ[X]) (x : ℕ → G) : act (P*Q) x = act P (act Q x) := by
  unfold act
  rw [map_mul, Module.End.mul_apply]

theorem act_add (P Q : ℤ[X]) (x : ℕ → G) : act (P+Q) x = act P x + act Q x := by
  simp [act]

theorem act_sum {ι : Type*} (s : Finset ι) (r : ι → ℤ[X]) (x : ℕ → G) :
    act (∑ j ∈ s, r j) x = ∑ j ∈ s, act (r j) x := by
  simp [act, map_sum, LinearMap.sum_apply]

theorem act_expand (Q : ℤ[X]) (x : ℕ → G) (i : ℕ) :
    act Q x i = ∑ j ∈ range (Q.natDegree+1), Q.coeff j • x (i+j) := by
  conv => lhs; rw [Q.as_sum_range_C_mul_X_pow]
  rw [act_sum, sum_apply]
  simp only [act_mul, act_C, Pi.smul_apply, act_X_pow]

theorem act_local (Q : ℤ[X]) {x y : ℕ → G} {i : ℕ}
    (h : ∀ j, j ≤ Q.natDegree → x (i+j) = y (i+j)) : act Q x i = act Q y i := by
  rw [act_expand, act_expand]
  exact sum_congr rfl fun j hj => congrArg (Q.coeff j • ·) (h _ (by simpa using hj))

theorem act_local_zero (Q : ℤ[X]) {x : ℕ → G} {i : ℕ}
    (h : ∀ j, j ≤ Q.natDegree → x (i+j) = 0) : act Q x i = 0 := by
  rw [act_local Q (y := 0) h]
  simp [act]

theorem act_diff (k : ℕ) (x : ℕ → G) : act ((X-C 1)^k) x = Δ_[1]^[k] x := by
  unfold act
  rw [map_pow, map_sub, aeval_X, C_1, map_one, Module.End.pow_apply]
  have e : (⇑(fwdDiff_aux.shiftₗ ℕ G 1 - 1) : (ℕ → G) → ℕ → G) = fwdDiff 1 := by
    funext f i
    simp [fwdDiff_aux.shiftₗ_apply, fwdDiff]
  rw [e]

theorem act_const (Q : ℤ[X]) (b : ℂ) (i : ℕ) :
    act Q (fun _ => b) i = ((Q.eval 1 : ℤ) : ℂ) * b := by
  simp [act_expand, eval_eq_sum_range, sum_mul, zsmul_eq_mul]

theorem unit_root {x : ℕ → ℂ} {b : ℂ} {Q : ℤ[X]}
    (hb : b ≠ 0) (hx : Δ_[1]^[k] x = fun _ => b)
    (hz : ∀ i, i ≤ k → act Q x i = 0) : Q.eval 1 = 0 := by
  have h0 := act_local_zero ((X - C 1) ^ k) (x := act Q x) (i := 0)
  rw [← act_mul, mul_comm, act_mul, act_diff, hx, act_const] at h0
  have hb' := h0 (fun j hj => hz _ (by rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hj; simpa))
  exact_mod_cast (mul_eq_zero.mp hb').resolve_right hb

/-- A recurrence on just the first k+1 positions suffices for a sequence
whose kth unit difference is a nonzero constant everywhere. -/
theorem recurrence_degree {x : ℕ → ℂ} {b : ℂ} {Q : ℤ[X]}
    (hb : b ≠ 0) (hx : Δ_[1]^[k] x = fun _ => b)
    (hq : Q ≠ 0) (hz : ∀ i, i ≤ k → act Q x i = 0) : k < Q.natDegree := by
  induction k generalizing Q x with
  | _ =>
    have e := unit_root hb hx hz
    obtain ⟨R, hR⟩ := (dvd_iff_isRoot.mpr (show Q.IsRoot 1 from e))
    rw [hR] at hq hz ⊢
    have hr := right_ne_zero_of_mul hq
    rw [natDegree_mul (left_ne_zero_of_mul hq) hr, natDegree_X_sub_C]
    first
    | omega
    | rename_i n ih
      have ha : Δ_[1]^[n] (Δ_[1] x) = fun _ => b := hx
      have he : ∀ i, i ≤ n → act R (Δ_[1] x) i = 0 := by
        intro i hi
        have ht := hz i (by omega)
        rw [mul_comm, act_mul, ← pow_one (X-C 1), act_diff, Function.iterate_one] at ht
        exact ht
      have := ih ha hr he
      omega

theorem transfer {P : ℂ[X]} {c : ℕ → ℤ} {Q : ℤ[X]} (hc : Samples N P c)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hw : P.natDegree + Q.natDegree ≤ N)
    (hz : ∀ i, i ≤ P.natDegree → act Q c i = 0) : P.natDegree < Q.natDegree := by
  let x := fun j : ℕ => P.eval (j : ℂ)
  have hd : ∀ n i, Δ_[1]^[n] x i = Δ_[1]^[n] P.eval (i : ℂ) := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
        ih, ih, Nat.cast_add, Nat.cast_one]
  have hx : Δ_[1]^[P.natDegree] x = fun _ => P.leadingCoeff * ↑P.natDegree.factorial := by
    ext i : 1
    rw [hd, P.fwdDiff_iter_degree_eq_factorial]
    simp [smul_eq_mul]
  apply recurrence_degree (by simp [hp, Nat.factorial_ne_zero]) hx hq
  intro i hi
  have h := congrArg (fun z : ℤ => (z : ℂ)) (hz i hi)
  rw [act_expand]
  simp only [act_expand, Int.cast_sum, zsmul_eq_mul, Int.cast_mul, Int.cast_id, Int.cast_zero] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl fun j hj => by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    dsimp [x]
    rw [zsmul_eq_mul, hc _ (by omega)]

end PolynomialDegreeGaps
