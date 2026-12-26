module

public import PolynomialDegreeGaps

/-! Proofs of the six statements for comparison. This module uses the proof
library alone. It is compiled separately from the Challenge. -/

public section
namespace DegreeGapReview
open Polynomial Real Filter
open scoped fwdDiff

/-- Theorem 1.1. A uniform gap for nonzero complex polynomials of degree at
most N with bounded integer samples on the full interval from 0 to N. -/
theorem uniform_degree_gap {N B : ℕ} (hL : 128 ≤ log (N : ℝ)) (hB : 0 < B)
    {P : ℂ[X]} (hP : P ≠ 0) (hk : P.natDegree ≤ N) {c : ℕ → ℤ}
    (hc : ∀ j ≤ N, P.eval (j : ℂ) = (c j : ℂ)) (hb : ∀ j ≤ N, (c j).natAbs ≤ B) :
    (P.natDegree : ℝ) ≤ log B / (log N - 8 * log (log N)) ∨
      (N : ℝ) - 264192 * (1 + log B / log N) * N * log (log N) / log N ≤ P.natDegree := by
  exact PolynomialDegreeGaps.degree_dichotomy_of_log hL hc hP hb hB hk

/-- Corollary 1.2. At every fixed power of N the low cutoff is the floor of
the exponent. The threshold in N is uniform in the polynomial and samples. -/
theorem fixed_power_gap {γ M : ℝ} (_hγ : 0 ≤ γ) (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ {P : ℂ[X]} {c : ℕ → ℤ},
      P.natDegree ≤ N → (∀ j ≤ N, P.eval (j : ℂ) = (c j : ℂ)) →
      (∀ j ≤ N, ((c j).natAbs : ℝ) ≤ M * (N : ℝ) ^ γ) →
      P.natDegree ≤ ⌊γ⌋₊ ∨
        (N : ℝ) - 264192 * (⌊γ⌋₊ + (2 : ℝ)) * N * log (log N) / log N ≤ P.natDegree := by
  filter_upwards [PolynomialDegreeGaps.fixed_power γ hM] with N hd
  intro P c hk hc hb
  exact hd hc (fun j hj => Nat.le_floor (hb j hj)) (Nat.floor_le (by positivity)) hk

/-- Example 1.3. Both ranges occur at multiplier one. The two polynomials
have complementary degrees and their binomial samples attain the same maximum. -/
theorem both_degrees {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᶠ N : ℕ in atTop,
      let g := ⌊γ⌋₊
      let L := (N : ℝ) - 264192 * ((g : ℝ) + 2) * N * log (log N) / log N
      (g : ℝ) < L ∧ L ≤ ((N - g : ℕ) : ℝ) ∧ ((N.choose g : ℕ) : ℝ) ≤ (N : ℝ) ^ γ ∧
      N.choose (N - g) = N.choose g ∧
      ∃ P Q : ℂ[X], P.natDegree = g ∧ Q.natDegree = N - g ∧
        ∀ j ≤ N, P.eval (j : ℂ) = (j.choose g : ℂ) ∧
          Q.eval (j : ℂ) = (j.choose (N - g) : ℂ) ∧
          j.choose g ≤ N.choose g ∧ j.choose (N - g) ≤ N.choose g := by
  filter_upwards [PolynomialDegreeGaps.both_branches hγ] with N hb
  let g := ⌊γ⌋₊
  obtain ⟨hN, hpow, _, _, hp, hq, hlow, hhigh⟩ := hb
  obtain ⟨_, hs, hh, hl, he, hm, _⟩ :=
    PolynomialDegreeGaps.high_binomial (show g ≤ N by omega)
  refine ⟨hlow, hhigh, (Nat.cast_le.mpr hm).trans hpow, he,
    PolynomialDegreeGaps.binomial g, PolynomialDegreeGaps.binomial (N - g), hp, hq, ?_⟩
  intro j hj
  refine ⟨?_, ?_, (hl j hj).2, (hh j hj).2⟩
  · simpa only [Int.cast_natCast] using PolynomialDegreeGaps.binomial_samples N g j hj
  · simpa only [Int.cast_natCast] using hs j hj

/-- Theorem 1.4. The threshold T depends only on the margin ρ. The
equivalence concerns all words of height at most B, including B = 0. -/
theorem forced_period_iff {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ T : ℕ, ∀ {s N a B : ℕ}, 0 < s → 0 < a → s * T ≤ N →
      (s : ℝ) * a ≤ (1 - ρ) * N →
      ((∀ c : ℕ → ℤ, (∀ i ≤ N, (c i).natAbs ≤ B) →
          (∀ i, i + s * a ≤ N → Δ_[s]^[a] c i = 0) →
          ∀ i, i + s ≤ N → c (i + s) = c i) ↔
        a = 1 ∨ s * (2 * B + 2) ≤ N + 1) := by
  simpa only [PolynomialDegreeGaps.Seq, PolynomialDegreeGaps.Bounded,
    PolynomialDegreeGaps.Vanishes, Nat.mul_one, Function.iterate_one, fwdDiff, sub_eq_zero]
    using PolynomialDegreeGaps.forced_period_iff hρ hρ'.le

/-- Theorem 7.1. A fixed power bound in N/s gives a polynomial on every
residue class and forces the lower order difference on every valid window. -/
theorem stride_rigidity {γ M ρ : ℝ} (hγ : 0 ≤ γ) (hM : 0 < M)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ T : ℕ, ∀ {s N a : ℕ} {c : ℕ → ℤ}, 0 < s → 0 < a → s * T ≤ N →
      (s : ℝ) * a ≤ (1 - ρ) * N →
      (∀ i ≤ N, ((c i).natAbs : ℝ) ≤ M * ((N : ℝ) / s) ^ γ) →
      (∀ i, i + s * a ≤ N → Δ_[s]^[a] c i = 0) →
      (∀ r < s, ∃ P : ℂ[X], P.natDegree ≤ ⌊γ⌋₊ ∧
        ∀ j, r + s * j ≤ N → P.eval (j : ℂ) = (c (r + s * j) : ℂ)) ∧
      ∀ i, i + s * (⌊γ⌋₊ + 1) ≤ N → Δ_[s]^[⌊γ⌋₊ + 1] c i = 0 := by
  obtain ⟨T, ht⟩ := PolynomialDegreeGaps.stride_rigidity hγ hM hρ hρ'
  refine ⟨T, ?_⟩
  intro s N a c hs ha hN hk hb hz
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.cast_succ] at hk
  obtain ⟨hd, hv⟩ := ht hs hN hk (fun i hi => Nat.le_floor (hb i hi))
    (Nat.floor_le (by positivity)) hz
  refine ⟨?_, hv⟩
  intro r hr
  refine ⟨_, hd r hr, ?_⟩
  intro j hj
  exact PolynomialDegreeGaps.newton_samples ((N - r) / s)
    (PolynomialDegreeGaps.slice s r c) j ((Nat.le_div_iff_mul_le hs).mpr (by
      rw [Nat.mul_comm]
      omega))

/-- Corollary 7.7, transfer step. A recurrence whose complex symbol divides
the power of the stride symbol implies the full difference equation on its
valid windows. This gives the sufficient direction of the periodicity test
and the rigidity conclusion, with no converse for a general divisor. -/
theorem divisor_difference {s a N : ℕ} (hs : 0 < s) {J : ℂ[X]} {c : ℕ → ℤ}
    (hd : J ∣ (X ^ s - 1) ^ a)
    (hz : ∀ i, i + J.natDegree ≤ N →
      ∑ j ∈ Finset.range (J.natDegree + 1), J.coeff j * (c (i + j) : ℂ) = 0) :
    ∀ i, i + s * a ≤ N → Δ_[s]^[a] c i = 0 := by
  exact PolynomialDegreeGaps.Kills.vanish hz hs hd

end DegreeGapReview
