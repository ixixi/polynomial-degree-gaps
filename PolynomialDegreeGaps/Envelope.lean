module

public import PolynomialDegreeGaps.Transfer
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Algebra.Polynomial.Roots

/-! Full rank via upper envelopes. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Finset Matrix

abbrev Grid (d l : ℕ) := Fin (d+1) × Fin (l+1)

variable {d l : ℕ} {I : Type*} [DecidableEq I]

/-- Each of the d+1 blocks consists of l+1 weighted copies of the same column. -/
noncomputable def design (h : Grid d l → ℕ) : Matrix (Grid d l) (Grid d l) ℤ[X] :=
  Matrix.of fun i z => X^(h i * (z.1 : ℕ)) * C ((h i : ℤ)^(z.2 : ℕ))

/-- Vanishing moments of a nowhere-zero measure impose a lower bound on its support. -/
theorem moments (s : Finset I) (h : I → ℕ) (hinj : Function.Injective h)
    (a : I → ℤ) (hs : s.Nonempty) (ha : ∀ i ∈ s, a i ≠ 0)
    (hm : ∀ u ≤ l, (∑ i ∈ s, a i * (h i : ℤ)^u) = 0) :
    l+2 ≤ s.card := by
  by_contra! hc
  obtain ⟨j,hj⟩ := hs
  let R : ℤ[X] := ∏ i ∈ s.erase j, (X - C (h i : ℤ))
  have hdeg : R.natDegree ≤ l := by
    unfold R
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hj]
    omega
  have he : ∑ i ∈ s, a i * R.eval (h i : ℤ) = 0 := by
    simp_rw [eval_eq_sum_range, Finset.mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro u hu
    have hu' : u ≤ l := by have := mem_range.mp hu; omega
    simp_rw [show ∀ i, a i * (R.coeff u * (h i : ℤ)^u) =
        R.coeff u * (a i * (h i : ℤ)^u) from fun _ => by ring]
    rw [← Finset.mul_sum, hm _ hu', mul_zero]
  rw [sum_eq_single_of_mem j hj] at he
  · have h0 := (mul_eq_zero.mp he).resolve_left (ha _ hj)
    unfold R at h0
    rw [eval_prod] at h0
    apply (prod_ne_zero_iff.mpr ?_) h0
    intro i hi
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro hij; exact (mem_erase.mp hi).1 (hinj (Int.ofNat_injective hij.symm))
  · intro i hi hij
    unfold R
    rw [eval_prod, prod_eq_zero (mem_erase.mpr ⟨hij,hi⟩), mul_zero]
    simp

omit [DecidableEq I] in
/-- For each successive slope test, all maximizing indices precede the
maximizing indices at any later test, in order of their h-values. -/
theorem ordered_faces (s : Finset I) (v h : I → ℕ) {j j' : ℕ} (hjj : j < j')
    {i i' : I} (hi : i ∈ s) (hi' : i' ∈ s)
    (hmi : ∀ t ∈ s, v t + h t * j ≤ v i + h i * j)
    (hmi' : ∀ t ∈ s, v t + h t * j' ≤ v i' + h i' * j') :
    h i ≤ h i' := by
  by_contra! e
  have hh := Nat.mul_pos (Nat.sub_pos_of_lt e) (Nat.sub_pos_of_lt hjj)
  rw [Nat.mul_sub, Nat.sub_mul, Nat.sub_mul] at hh
  have hx := Nat.mul_le_mul_right j e.le
  have hy := Nat.mul_le_mul_right j' e.le
  specialize hmi i' hi'
  specialize hmi' i hi
  omega

theorem envelope_count (s : Finset I) (hs : s.Nonempty) (v h : I → ℕ)
    (hinj : Function.Injective h)
    (faces : Fin (d+1) → Finset I)
    (hsub : ∀ j, faces j ⊆ s)
    (hmax : ∀ j i, i ∈ faces j → ∀ t ∈ s, v t + h t * j.val ≤ v i + h i * j.val)
    (hsize : ∀ j, l+2 ≤ (faces j).card) :
    (d+1)*(l+1) < s.card := by
  have he : ∀ j, (faces j).Nonempty := fun j => card_pos.mp (by have := hsize j; omega)
  choose b hb hm using fun j => exists_max_image (faces j) h (he j)
  let t := fun j => (faces j).erase (b j)
  have hlt : ∀ j i, i ∈ t j → h i < h (b j) := by
    intro j i hi
    obtain ⟨hne,hs'⟩ := mem_erase.mp hi
    exact lt_of_le_of_ne (hm _ _ hs') (fun e => hne (hinj e))
  have sep : ∀ j j', j < j' → Disjoint (t j) (t j') := by
    intro j j' hjj
    refine disjoint_left.mpr fun i hi hi' => ?_
    have hmi := hmax _ _ (hb j)
    have hmi' := hmax _ _ (mem_erase.mp hi').2
    exact (hlt _ _ hi).not_ge
      (ordered_faces s v h (Fin.lt_def.mp hjj) (hsub _ (hb j))
        (hsub _ (mem_erase.mp hi').2) hmi hmi')
  have hd : (↑(univ : Finset (Fin (d+1))) : Set _).PairwiseDisjoint t := by
    intro j _ j' _ hj
    rcases lt_or_gt_of_ne hj with e|e
    · exact sep _ _ e
    · exact (sep _ _ e).symm
  obtain ⟨i,hi,hmi⟩ := exists_max_image s h hs
  have hstrict : univ.biUnion t ⊂ s := by
    refine ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
      exact hsub j (mem_erase.mp hj).2
    · intro sub
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (sub hi)
      exact (hlt _ _ hj).not_ge (hmi _ (hsub _ (hb j)))
  refine lt_of_le_of_lt ?_ (card_lt_card hstrict)
  rw [card_biUnion hd]
  calc
    _ = ∑ _j : Fin (d+1), (l+1) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      unfold t
      rw [card_erase_of_mem (hb _)]
      have := hsize j
      omega

theorem design_det (h : Grid d l → ℕ) (hinj : Function.Injective h) :
    (design h).det ≠ 0 := by
  intro hn
  obtain ⟨v,hv,hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hn
  let s := univ.filter fun i => v i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let w := fun (j : Fin (d+1)) i => (v i).natDegree + h i * j.val
  choose r hr hm using fun j => exists_max_image s (w j) hs
  let t := fun j => s.filter fun i => w j i = w j (r j)
  have ht : ∀ j, (t j).Nonempty := fun j => ⟨r j, mem_filter.mpr ⟨hr _,rfl⟩⟩
  have hsub : ∀ j, t j ⊆ s := fun _ => filter_subset _ _
  have hmax : ∀ j i, i ∈ t j → ∀ a ∈ s, w j a ≤ w j i := by
    intro j i hi a ha
    rw [(mem_filter.mp hi).2]
    exact hm _ _ ha
  have sz : ∀ j, l+2 ≤ (t j).card := by
    intro j
    apply moments _ h hinj (fun i => (v i).leadingCoeff) (ht _)
    · exact fun _ hi => leadingCoeff_ne_zero.mpr (mem_filter.mp (hsub _ hi)).2
    intro u hu
    let J : Grid d l := (j,⟨u,by omega⟩)
    let n := w j (r j)
    have e := congrArg (fun b : Grid d l → ℤ[X] => (b J).coeff n) hv0
    change (∑ i, v i * design h i J).coeff n = (0 : ℤ[X]).coeff n at e
    rw [Polynomial.finsetSum_coeff, coeff_zero] at e
    refine Eq.trans ?_ e
    symm
    rw [← sum_subset (show t j ⊆ univ from subset_univ _) ?_]
    · apply sum_congr rfl
      intro i hi
      change (v i * (X^(h i * j.val) * C ((h i : ℤ)^u))).coeff n = _
      have hi' : n = (v i).natDegree + h i * j.val := (mem_filter.mp hi).2.symm
      rw [← mul_assoc, coeff_mul_C, hi', coeff_mul_X_pow]
      rfl
    · intro i _ hi
      change (v i * (X^(h i * j.val) * C ((h i : ℤ)^u))).coeff n = 0
      by_cases hx : v i = 0
      · simp [hx]
      have his : i ∈ s := mem_filter.mpr ⟨mem_univ _,hx⟩
      have hy : w j i < n :=
        lt_of_le_of_ne (hm _ _ his) (fun eq => hi (mem_filter.mpr ⟨his,eq⟩))
      change (v i).natDegree + h i * j.val < n at hy
      rw [← mul_assoc, coeff_mul_C, coeff_mul_X_pow', ite_eq_left (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have e := envelope_count s hs (fun i => (v i).natDegree) h hinj t hsub hmax sz
  have hs' : s.card ≤ (d+1)*(l+1) := by
    simpa [Grid] using s.card_le_univ
  exact (not_lt.mpr hs') e

end PolynomialDegreeGaps
