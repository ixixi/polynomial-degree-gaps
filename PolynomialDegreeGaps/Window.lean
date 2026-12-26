module

public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic

/-! Integer windows, prime strides and height. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset
open scoped fwdDiff

variable {N i h d p B : ℕ}

/-- Two extensions of the same window give the same iterated difference. -/
theorem locality {R : Type*} [AddCommGroup R] (c c' : ℕ → R)
    (w : i + h*d ≤ N) (eq : ∀ j, i ≤ j → j ≤ N → c j = c' j) :
    Δ_[h]^[d] c i = Δ_[h]^[d] c' i := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [smul_eq_mul, mul_comm j h, eq _ (Nat.le_add_right _ _) (by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left h hj') i).trans w)]

variable (R : Type*) [CommRing R] in
/-- Translation by one, used to evaluate polynomials in the shift. -/
def shift : Module.End R (ℕ → R) where
  toFun x i := x (i + 1)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem shift_pow {R : Type*} [CommRing R] (c : ℕ → R) (h i : ℕ) :
    (shift R ^ h) c i = c (i+h) := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (shift R ^ h) c (i+1) = _
    rw [ih, show i+1+h = i + h.succ by omega]

theorem eval_diff {R : Type*} [CommRing R] (c : ℕ → R) (h n : ℕ) :
    aeval (shift R) (((X : R[X]) ^ h - 1) ^ n) c = Δ_[h]^[n] c := by
  rw [map_pow, map_sub, map_one, aeval_X_pow, Module.End.pow_apply]
  have hs : (⇑(shift R ^ h - 1) : (ℕ → R) → ℕ → R) = fwdDiff h := by
    funext x i
    exact congrArg (· - x i) (shift_pow x h i)
  rw [hs]

theorem cast_diff {R : Type*} [CommRing R] (c : ℕ → ℤ) (h n i : ℕ) :
    (↑(Δ_[h]^[n] c i) : R) = Δ_[h]^[n] (fun j => (c j : R)) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
      Int.cast_sub, ih, ih]

theorem frobenius_symbol (hp : Nat.Prime p) (d : ℕ) :
    ((X : (ZMod p)[X]) ^ p - 1)^d = (X^1-1)^(p*d) := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  rw [pow_one, pow_mul, sub_pow_char (p := p), one_pow]

theorem window_congruence (hp : Nat.Prime p) (c : ℕ → ℤ)
    (w : i+p*d ≤ N) :
    Δ_[p]^[d] c i ≡ Δ_[1]^[p*d] c i [ZMOD p] := by
  let x := fun j => if j ≤ N then c j else 0
  have eq : ∀ j, i ≤ j → j ≤ N → c j = x j := by
    intro j _ hj
    simp [x,hj]
  rw [locality c x w eq, locality c x (h := 1) (d := p*d) (by simpa) eq,
    ← ZMod.intCast_eq_intCast_iff, cast_diff, cast_diff, ← eval_diff, ← eval_diff,
    frobenius_symbol hp]

/-- Only the values on the indicated interval have to be integers. -/
def Samples (N : ℕ) (P : ℂ[X]) (c : ℕ → ℤ) : Prop :=
  ∀ j, j ≤ N → P.eval (j : ℂ) = (c j : ℂ)

variable {P : ℂ[X]} {c : ℕ → ℤ}

theorem Samples.eval_step (hc : Samples N P c) (w : i + d ≤ N) :
    ((Δ_[1]^[d] c i : ℤ) : ℂ) = Δ_[1]^[d] P.eval (i : ℂ) := by
  induction d generalizing i with
  | zero => exact (hc _ w).symm
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
      Int.cast_sub, ih (i := i + 1) (by omega), ih (i := i) (by omega), Nat.cast_add, Nat.cast_one]

theorem Samples.stride_dvd (hc : Samples N P c) (hp : Nat.Prime p) (w : i + p*d ≤ N)
    (hk : P.natDegree < p*d) : (p : ℤ) ∣ Δ_[p]^[d] c i := by
  have hz : Δ_[1]^[p*d] c i = 0 := by
    apply Int.cast_injective (α := ℂ)
    rw [hc.eval_step w, Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hk]
    simp
  apply Int.modEq_zero_iff_dvd.mp
  exact (window_congruence hp c w).trans (by rw [hz])

/-- The strict inequality on the degree cannot be weakened at the right endpoint. -/
theorem boundary : ∃ (P : ℂ[X]) (c : ℕ → ℤ), P.natDegree = 2 ∧
    Samples 2 P c ∧ ¬ (2:ℤ) ∣ Δ_[2]^[1] c 0 := by
  let P : ℂ[X] := C (2 : ℂ)⁻¹ * (X^2 - X)
  refine ⟨P, (fun j => if j = 2 then 1 else 0), ?_, ?_, ?_⟩
  · unfold P
    have hx : (X : ℂ[X]).natDegree < (X^2 : ℂ[X]).natDegree := by simp
    rw [natDegree_C_mul (by simp), natDegree_sub_eq_left_of_natDegree_lt hx]
    simp
  · intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [P]
  · norm_num [fwdDiff]

def Bounded (N B : ℕ) (c : ℕ → ℤ) : Prop := ∀ j, j ≤ N → (c j).natAbs ≤ B

theorem Bounded.diff (hb : Bounded N B c) (w : i + h*d ≤ N) :
    (Δ_[h]^[d] c i).natAbs ≤ 2^d * B := by
  induction d generalizing i with
  | zero => simpa using hb i (by simpa using w)
  | succ d ih =>
    rw [Function.iterate_succ_apply', fwdDiff]
    rw [Nat.mul_succ] at w
    calc
      _ ≤ _ := Int.natAbs_sub_le _ _
      _ ≤ 2^d*B + 2^d*B := Nat.add_le_add (ih (i := i+h) (by omega)) (ih (by omega))
      _ = _ := by ring

theorem Samples.dilate (hc : Samples N P c) (w : h*d ≤ N) :
    Samples d (P.comp (C (h:ℂ) * X)) (fun j => c (j*h)) := by
  intro j hj
  rw [eval_comp, eval_mul, eval_C, eval_X, mul_comm, ← Nat.cast_mul, hc _ (by
    rw [Nat.mul_comm j h]; exact (Nat.mul_le_mul_left _ hj).trans w)]

theorem diff_dilate {R : Type*} [AddCommGroup R] (f : ℕ → R) (h d i : ℕ) :
    Δ_[1]^[d] (fun j => f (j*h)) i = Δ_[h]^[d] f (i*h) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Nat.succ_mul]

theorem Samples.highest (hc : Samples N P c) (hh : 0 < h) (w : h*P.natDegree ≤ N) :
    ((Δ_[h]^[P.natDegree] c 0 : ℤ) : ℂ) =
      P.leadingCoeff * (h : ℂ)^P.natDegree * ↑P.natDegree.factorial := by
  have hz : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hg : (C (h : ℂ) * X).natDegree = 1 := by rw [natDegree_C_mul hz, natDegree_X]
  have hs := (hc.dilate w).eval_step (d := P.natDegree) (i := 0) (by omega)
  rw [diff_dilate, Nat.zero_mul] at hs
  have he := (P.comp (C (h : ℂ) * X)).fwdDiff_iter_degree_eq_factorial
  rw [natDegree_comp, hg, mul_one, leadingCoeff_comp (by rw [hg]; decide), leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X] at he
  rw [hs, he]
  simp [smul_eq_mul]

theorem Samples.highest_ne (hc : Samples N P c) (hP : P ≠ 0) (w : P.natDegree ≤ N) :
    Δ_[1]^[P.natDegree] c 0 ≠ 0 := by
  have he := hc.highest (h := 1) (by decide) (by simpa using w)
  intro hz
  rw [hz] at he
  have hn := Nat.factorial_ne_zero P.natDegree
  simp [hP,hn] at he

theorem Samples.height_bound (hc : Samples N P c) (hP : P ≠ 0) (hb : Bounded N B c)
    (hh : 0 < h) (w : h*P.natDegree ≤ N) : h^P.natDegree ≤ 2^P.natDegree * B := by
  have hk : P.natDegree ≤ N := (Nat.le_mul_of_pos_left _ hh).trans w
  have he : Δ_[h]^[P.natDegree] c 0 = (h:ℤ)^P.natDegree * Δ_[1]^[P.natDegree] c 0 := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast, hc.highest hh w,
      hc.highest (h := 1) (by decide) (by simpa using hk)]
    simp only [Nat.cast_one, one_pow]
    ring
  have hw := hb.diff (h := h) (i := 0) (d := P.natDegree) (by simpa using w)
  rw [he, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hw
  exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (hc.highest_ne hP hk))).trans hw

end PolynomialDegreeGaps
