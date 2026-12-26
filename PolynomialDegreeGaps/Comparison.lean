module

public import PolynomialDegreeGaps.Fixed
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Conversions for comparing the gap with bounds for samples in [0,m]. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Real Filter

/-- A bound on the diameter of an integer interval suffices, regardless of
the position of that interval. -/
theorem center_interval {N B : ℕ} {b : ℤ} {c : Seq} {P : ℂ[X]} (hc : Samples N P c)
    (hr : ∀ j ≤ N, b ≤ c j ∧ c j ≤ b + 2*B) :
    let z := b + (B:ℤ)
    (P - C (z:ℂ)).natDegree = P.natDegree ∧
      Samples N (P - C (z:ℂ)) (fun j => c j - z) ∧ Bounded N B (fun j => c j - z) := by
  refine ⟨natDegree_sub_C, ?_, ?_⟩
  · intro j hj
    rw [eval_sub, eval_C, hc j hj, Int.cast_sub]
  · intro j hj
    obtain ⟨hl,hu⟩ := hr j hj
    dsimp
    omega

/-- The size condition in the second theorem of Cohen, Shpilka and Tal
eventually holds at every fixed power strictly less than d. -/
theorem range_growth {γ : ℝ} (M : ℝ) {d : ℕ} (hd : 0 < d) (he : γ < d) :
    ∀ᶠ N : ℕ in atTop, 15*d ≤ 2*N ∧
      M * (N:ℝ)^γ ≤ (((N:ℝ)-d)/(2*d))^d / Real.sqrt (7*d) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)^((d:ℝ)-γ)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (15*d),
    h.eventually (eventually_ge_atTop (M * Real.sqrt (7*d) * (4*d)^d))] with N hN hpow
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have half : (2:ℝ)*d ≤ N := by exact_mod_cast (show 2*d ≤ N by omega)
  have hu : (N:ℝ)/(4*d) ≤ ((N:ℝ)-d)/(2*d) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left half (Nat.cast_nonneg d)]
  refine ⟨by omega, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hu d)
  rw [div_pow, le_div_iff₀ (by positivity)]
  rw [rpow_sub hn, rpow_natCast, le_div_iff₀ (by positivity)] at hpow
  exact le_trans (le_of_eq (by ring)) hpow

end PolynomialDegreeGaps
