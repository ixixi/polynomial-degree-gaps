module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic

/-! # Polynomial degree gaps and a sharp periodicity threshold

The statements use Mathlib alone. An integer word is extended to the natural
numbers for convenience. Only positions from 0 to N enter a hypothesis or
conclusion. The notation Δ_[s]^[a] iterates the forward difference with stride
s exactly a times. The proofs are in DegreeGapReview.Solution.
-/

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
  sorry

/-- Corollary 1.2. At every fixed power of N the low cutoff is the floor of
the exponent. The threshold in N is uniform in the polynomial and samples. -/
theorem fixed_power_gap {γ M : ℝ} (_hγ : 0 ≤ γ) (hM : 0 < M) :
    ∀ᶠ N : ℕ in atTop, ∀ {P : ℂ[X]} {c : ℕ → ℤ},
      P.natDegree ≤ N → (∀ j ≤ N, P.eval (j : ℂ) = (c j : ℂ)) →
      (∀ j ≤ N, ((c j).natAbs : ℝ) ≤ M * (N : ℝ) ^ γ) →
      P.natDegree ≤ ⌊γ⌋₊ ∨
        (N : ℝ) - 264192 * (⌊γ⌋₊ + (2 : ℝ)) * N * log (log N) / log N ≤ P.natDegree := by
  sorry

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
  sorry

/-- Theorem 1.4. The threshold T depends only on the margin ρ. The
equivalence concerns all words of height at most B, including B = 0. -/
theorem forced_period_iff {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ T : ℕ, ∀ {s N a B : ℕ}, 0 < s → 0 < a → s * T ≤ N →
      (s : ℝ) * a ≤ (1 - ρ) * N →
      ((∀ c : ℕ → ℤ, (∀ i ≤ N, (c i).natAbs ≤ B) →
          (∀ i, i + s * a ≤ N → Δ_[s]^[a] c i = 0) →
          ∀ i, i + s ≤ N → c (i + s) = c i) ↔
        a = 1 ∨ s * (2 * B + 2) ≤ N + 1) := by
  sorry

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
  sorry

/-- Corollary 7.7, transfer step. A recurrence whose complex symbol divides
the power of the stride symbol implies the full difference equation on its
valid windows. This gives the sufficient direction of the periodicity test
and the rigidity conclusion, with no converse for a general divisor. -/
theorem divisor_difference {s a N : ℕ} (hs : 0 < s) {J : ℂ[X]} {c : ℕ → ℤ}
    (hd : J ∣ (X ^ s - 1) ^ a)
    (hz : ∀ i, i + J.natDegree ≤ N →
      ∑ j ∈ Finset.range (J.natDegree + 1), J.coeff j * (c (i + j) : ℂ) = 0) :
    ∀ i, i + s * a ≤ N → Δ_[s]^[a] c i = 0 := by
  sorry

end DegreeGapReview
