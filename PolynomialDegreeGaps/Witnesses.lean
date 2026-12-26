module

public import PolynomialDegreeGaps.Fixed

/-! Binomial polynomials witnessing both sides of the fixed-power gap. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Real Filter Topology Polynomial

/-- The complementary binomials attain their common maximum at N. -/
theorem high_binomial {N g : ℕ} (hg : g ≤ N) :
    (binomial (N-g)).natDegree = N-g ∧
    Samples N (binomial (N-g)) (fun j => (j.choose (N-g) : ℤ)) ∧
    (∀ j ≤ N, (0:ℤ) ≤ j.choose (N-g) ∧ j.choose (N-g) ≤ N.choose g) ∧
    (∀ j ≤ N, (0:ℤ) ≤ j.choose g ∧ j.choose g ≤ N.choose g) ∧
    N.choose (N-g) = N.choose g ∧ N.choose g ≤ N^g ∧ N-(binomial (N-g)).natDegree = g := by
  refine ⟨binomial_degree _, binomial_samples N _, ?_, ?_, Nat.choose_symm hg,
    Nat.choose_le_pow N g, ?_⟩
  · intro j hj
    exact ⟨by positivity, (Nat.choose_le_choose _ hj).trans_eq (Nat.choose_symm hg)⟩
  · intro j hj
    exact ⟨by positivity, Nat.choose_le_choose _ hj⟩
  · rw [binomial_degree, Nat.sub_sub_self hg]

/-- With multiplier one, the two binomials have the same height bound.
For large N their degrees belong to opposite sides of the disjoint gap. -/
theorem both_branches {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᶠ N : ℕ in atTop,
      let g := ⌊γ⌋₊
      let L := (N:ℝ) - 264192 * ((g:ℝ)+2) * N * log (log N) / log N
      2*g < N ∧ ((N^g:ℕ):ℝ) ≤ (N:ℝ)^γ ∧
      Bounded N (N^g) (fun j => (j.choose g : ℤ)) ∧
      Bounded N (N^g) (fun j => (j.choose (N-g) : ℤ)) ∧
      (binomial g).natDegree = g ∧ (binomial (N-g)).natDegree = N-g ∧
      (g:ℝ) < L ∧ L ≤ ((N-g:ℕ):ℝ) := by
  let g := ⌊γ⌋₊
  let C := 264192 * ((g:ℝ)+2)
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => C * (log (log n) / log n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul C
  filter_upwards [fixed_power γ (by norm_num : 0 < (1:ℝ)), eventually_gt_atTop (2*g),
    hh.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with N fx hN he
  have hgB : ((N^g:ℕ):ℝ) ≤ (N:ℝ)^γ := by
    rw [Nat.cast_pow, ← rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
      (Nat.floor_le hγ)
  obtain ⟨hd,hs,hb,_,_,hpow,_⟩ := high_binomial (show g ≤ N by omega)
  have hb' : Bounded N (N^g) (fun j => (j.choose (N-g):ℤ)) := by
    intro j hj
    rw [Int.natAbs_natCast]
    exact ((hb j hj).2).trans hpow
  refine ⟨hN, hgB, binomial_bound N g, hb', binomial_degree g, hd, ?_, ?_⟩
  · change (g:ℝ) < (N:ℝ) - C * N * log (log N) / log N
    rw [show C * N * log (log N) / log N = C * (log (log N) / log N) * N by ring]
    have ht : (2:ℝ)*g < N := by exact_mod_cast hN
    linarith [mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg N)]
  · have h := fx hs hb' (by simpa using hgB) (hd.le.trans (Nat.sub_le _ _))
    rw [hd] at h
    exact h.resolve_left (show ¬ N-g ≤ g by omega)

end PolynomialDegreeGaps
