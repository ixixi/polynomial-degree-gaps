module

public import PolynomialDegreeGaps.Elimination

/-! From many stride tests to one short finite recurrence. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset Matrix

variable {N d l p H Y W : ℕ} {h : Grid d l → ℕ}
    {a : Fin (d+1) → ℤ} {c : Seq}

def combine (a : Fin (d+1) → ℤ) (s : ℕ) (c : Seq) (t : ℕ) : ℤ :=
  ∑ j : Fin (d+1), a j * c (t + s * j.val)

def pack (a : Fin (d+1) → ℤ) (p : ℕ) (c : Seq) (j : Fin (d+1)) : Seq :=
  a j • (fun t => c (t + p * j.val))

theorem action_pack (Q : ℤ[X]) (j : Fin (d+1)) (t : ℕ) :
    act Q (pack a p c j) t = a j * act Q c (t + p * j.val) := by
  unfold pack
  rw [act_scale, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  rw [act_expand, act_expand]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [Nat.add_right_comm]

theorem rows_pack (t : ℕ) (i : Grid d l) :
    applyMat (design h) (layer 0 (pack a p c)) i t = combine a (p+h i) c t := by
  rw [design_layer, Fin.val_zero, pow_zero, one_mul, combine]
  apply sum_congr rfl
  intro j _
  rw [pack, Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  congr 2
  ring

/-- Cover all start positions by overlapping or adjacent translates of a single interval. -/
theorem cover {n R : ℕ} (hp : 0 < p) (hr : p ≤ R+1) (hn : n ≤ d*p+R) :
    ∃ j : Fin (d+1), ∃ t ≤ R, n = t+p*j.val := by
  by_cases e : n/p ≤ d
  · exact ⟨⟨n/p,by omega⟩, n%p, by have := Nat.mod_lt n hp; omega,
      (Nat.mod_add_div n p).symm⟩
  · have le : p*d ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.mul_le_mul_right p (le_of_not_ge e)).trans (Nat.div_mul_le_self _ _)
    rw [Nat.mul_comm d p] at hn
    exact ⟨⟨d,by omega⟩,n-p*d,by omega,(Nat.sub_add_cancel le).symm⟩

/-- No assumption on the recurrence of the original word or primality of
the chosen strides is needed. Y bounds complete weighted sums. -/
theorem short_recurrence
    (hinj : Function.Injective h) (hh : ∀ i, h i ≤ H) (hp : 0 < p)
    (ha : ∀ j, a j ≠ 0)
    (ht : threshold d l H Y < p^(l+1))
    (hw : 2*delay d l H + p ≤ W+1)
    (test : ∀ i t, t ≤ W → ((p+h i : ℕ) : ℤ) ∣ combine a (p+h i) c t)
    (bound : ∀ i t, t ≤ W → (combine a (p+h i) c t).natAbs ≤ Y) :
    let Q := (design h).det^2
    Q ≠ 0 ∧ Q.natDegree ≤ 2*delay d l H ∧
    ∀ n, n+2*delay d l H ≤ W + d*p → act Q c n = 0 := by
  let z := fun i t => combine a (p+h i) c t / ((p+h i : ℕ) : ℤ)
  have row : Rows h p W z (pack a p c) := by
    intro i t ht'
    rw [rows_pack, ← Nat.cast_add]
    exact (Int.mul_ediv_cancel' (test i t ht')).symm
  have hz : ∀ i t, t ≤ W → p*(z i t).natAbs ≤ Y := by
    intro i t ht'
    have e := bound i t ht'
    rw [← Int.mul_ediv_cancel' (test i t ht'), Int.natAbs_mul, Int.natAbs_natCast] at e
    exact (Nat.mul_le_mul_right _ (Nat.le_add_right p _)).trans e
  refine ⟨pow_ne_zero _ (design_det h hinj), ?_, ?_⟩
  · rw [natDegree_pow]
    exact Nat.mul_le_mul_left _ (det_cost hh).degree
  intro n hn
  obtain ⟨j,t,ht',rfl⟩ := cover (d := d) (n := n) (R := W-2*delay d l H)
    hp (by omega) (by omega)
  have e := row.eliminate hh hp hz ht j t (by omega)
  rw [action_pack] at e
  exact (mul_eq_zero.mp e).resolve_left (ha j)

theorem offsets {s : Finset ℕ} (hs : size d l ≤ s.card)
    (hl : ∀ r ∈ s, p ≤ r ∧ r ≤ p+H) :
    ∃ h : Grid d l → ℕ, Function.Injective h ∧ (∀ i, h i ≤ H) ∧ (∀ i, p+h i ∈ s) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (α := Grid d l) (β := s) (by simpa only [Fintype.card_coe, grid_card])
  have hlo := fun i => hl (f i).val (f i).property
  refine ⟨fun i => (f i).val-p,?_,?_,?_⟩
  · intro i j e
    dsimp only at e
    apply f.injective
    apply Subtype.ext
    have := hlo i
    have := hlo j
    omega
  · intro i
    have := hlo i
    dsimp only
    omega
  · intro i
    dsimp only
    rw [Nat.add_sub_of_le (hlo _).1]
    exact (f i).property

end PolynomialDegreeGaps
