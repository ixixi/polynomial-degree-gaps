module

public import PolynomialDegreeGaps.Parameters.Dichotomy
public import PolynomialDegreeGaps.Interpolation

/-! Converting the quantitative gap to a sharp integer bound at fixed polynomial growth. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Real Filter Topology Polynomial

/-- The strict margin for rounding the degree is uniform in the polynomial. -/
theorem power_window (γ M : ℝ) :
    ∀ᶠ N : ℕ in atTop, 1 < log (N:ℝ) ∧ 8 * log (log (N:ℝ)) < log (N:ℝ) ∧
      log M + γ * log N < (⌊γ⌋₊ + (1:ℝ)) * (log N - 8 * log (log N)) := by
  let b := (⌊γ⌋₊ : ℝ) + 1
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => log M / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hL
  have h2 : Tendsto (fun n : ℕ => 8 * (log (log n) / log n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul (8:ℝ)
  have h3 : Tendsto (fun n : ℕ => log M / log n + b * (8 * (log (log n) / log n)))
      atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using h1.add (h2.const_mul b)
  filter_upwards [hL.eventually (eventually_gt_atTop 1),
    h2.eventually_lt_const (by norm_num : (0:ℝ) < 1),
    h3.eventually_lt_const (sub_pos.mpr (show γ < b from Nat.lt_floor_add_one γ))]
      with n hn h2' h3'
  have pos : 0 < log (n:ℝ) := by linarith
  refine ⟨hn, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ pos, one_mul] at h2'
    exact h2'
  · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_lt_iff₀ pos] at h3'
    change log M + γ * log n < b * _
    linarith only [h3']

theorem fixed_of_bounds {γ M : ℝ} {N k B : ℕ}
    (hM : 0 < M) (hB : 0 < B) (hg : (B:ℝ) ≤ M * (N:ℝ)^γ)
    (hw : 1 < log (N:ℝ) ∧ 8 * log (log (N:ℝ)) < log (N:ℝ) ∧
      log M + γ * log N < (⌊γ⌋₊ + (1:ℝ)) * (log N - 8 * log (log N)))
    (h : (k:ℝ) ≤ log B / (log N - 8 * log (log N)) ∨
      (N:ℝ) - 264192 * (1 + log B / log N) * N * log (log N) / log N ≤ k) :
    k ≤ ⌊γ⌋₊ ∨
      (N:ℝ) - 264192 * (⌊γ⌋₊ + (2:ℝ)) * N * log (log N) / log N ≤ k := by
  obtain ⟨hl,hd,hb⟩ := hw
  have hp : 0 < log (N:ℝ) := by linarith
  have hN : 0 < (N:ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (by
    intro e
    rw [← e, log_zero] at hp
    exact lt_irrefl _ hp)
  have hu := log_le_log (show 0 < (B:ℝ) by positivity) hg
  rw [log_mul hM.ne' (rpow_pos_of_pos hN γ).ne', log_rpow hN] at hu
  have hl' := log_pos hl
  rcases h with h|h
  · left
    have t := h.trans_lt ((div_lt_iff₀ (sub_pos.mpr hd)).mpr (hu.trans_lt hb))
    exact Nat.le_of_lt_succ (by exact_mod_cast t)
  · right
    have e : log B / log N ≤ (⌊γ⌋₊:ℝ) + 1 := by
      apply (div_le_iff₀ hp).mpr
      exact (hu.trans hb.le).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    refine le_trans (sub_le_sub_left ?_ _) h
    gcongr 264192 * ?_ * (N:ℝ) * log (log N) / log N
    linarith

/-- A fixed exponent and a fixed multiplier suffice. The polynomial and
the integer values may change with N. The zero polynomial is included. -/
theorem fixed_power (γ : ℝ) {M : ℝ} (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ {P : ℂ[X]} {c : Seq} {B : ℕ},
      Samples N P c → Bounded N B c → (B:ℝ) ≤ M * (N:ℝ)^γ → P.natDegree ≤ N →
      P.natDegree ≤ ⌊γ⌋₊ ∨
        (N:ℝ) - 264192 * (⌊γ⌋₊ + (2:ℝ)) * N * log (log N) / log N ≤ P.natDegree := by
  filter_upwards [degree_dichotomy, power_window γ M] with N dich hw
  intro P c B hc hb hg hk
  by_cases hp : P = 0
  · exact Or.inl (by simp [hp])
  have hB : 0 < B := by
    by_contra! h
    have hz := hb.diff (i := 0) (h := 1) (d := P.natDegree) (by simpa using hk)
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hz
    exact (Int.natAbs_pos.mpr (hc.highest_ne hp hk)).not_ge hz
  exact fixed_of_bounds hM hB hg hw (dich hc hp hb hB hk)

/-- Every nonnegative exponent admits examples attaining the low endpoint. -/
theorem sharp_at_power (γ : ℝ) (hγ : 0 ≤ γ) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (P : ℂ[X]) (c : Seq) (B : ℕ), P ≠ 0 ∧ Samples N P c ∧ Bounded N B c ∧
      P.natDegree = ⌊γ⌋₊ ∧ (B:ℝ) ≤ (N:ℝ)^γ := by
  refine ⟨binomial ⌊γ⌋₊, _, _, binomial_ne _, binomial_samples N _, binomial_bound N _,
    binomial_degree _, ?_⟩
  rw [Nat.cast_pow, ← rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (Nat.floor_le hγ)

end PolynomialDegreeGaps
