module

public import PolynomialDegreeGaps.Progressions
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Integer samples, and the affine alternative used to compare periodicity arguments. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Polynomial Real Filter Topology
open scoped fwdDiff

/-- The integer hypothesis in stride rigidity cannot be dropped. -/
theorem real_obstruction {N : ℕ} (hN : 4 ≤ N) :
    let c := fun i : ℕ => (i : ℝ) / N
    2 ≤ (N : ℝ)/2 ∧ (∀ i ≤ N, 0 ≤ c i ∧ c i ≤ 1) ∧
      (∀ i : ℕ, i+2 ≤ N → Δ_[1]^[2] c i = 0) ∧
      (∀ i : ℕ, i+1 ≤ N → Δ_[1] c i = 1/(N:ℝ) ∧ 0 < Δ_[1] c i) := by
  have hn : (4:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by linarith
  have h1 (i : ℕ) : Δ_[1] (fun j : ℕ => (j:ℝ)/N) i = 1/(N:ℝ) := by
    simp only [fwdDiff, Nat.cast_add, Nat.cast_one]
    ring
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro i hi
    exact ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast hi)⟩
  · intro i _
    change Δ_[1] (Δ_[1] (fun j : ℕ => (j:ℝ)/N)) i = 0
    rw [fwdDiff, h1, h1, sub_self]
  · intro i _
    exact ⟨h1 i, (h1 i).symm ▸ one_div_pos.mpr hp⟩

/-- Compare the loss in the fixed-power estimate with the base-two iterated logarithm. -/
theorem compare_losses (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      C*n*log (log n)/log n ≤ 4*n/logb 2 (logb 2 n) := by
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hD := tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)
  have hD' : Tendsto (fun n : ℕ => logb 2 (logb 2 n)) atTop atTop :=
    hD.comp (hD.comp tendsto_natCast_atTop_atTop)
  have h₂ := (isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp hL
  have h₁ := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have h : Tendsto (fun n : ℕ => C * (log (log n)^2 / log n -
      log (log 2) * (log (log n)/log n)) / log 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero, sub_zero, zero_div] using
      ((h₂.sub (h₁.const_mul (log (log 2)))).const_mul C).div_const (log 2)
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    hD'.eventually (eventually_gt_atTop 0),
    h.eventually_lt_const (by norm_num : (0:ℝ) < 4)] with n hn hd hle
  rw [le_div_iff₀ hd]
  have e := mul_le_mul_of_nonneg_right hle.le (Nat.cast_nonneg n)
  rw [logb, logb, log_div hn.ne' (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  exact le_trans (le_of_eq (by ring)) e

/-- In particular this proves the affine alternative at linear height
without assuming any external degree bound. -/
theorem affine_gap {M γ : ℝ} (hM : 0 < M) (hγ : 1 ≤ γ) (hγ' : γ < 2) :
    ∀ᶠ n : ℕ in atTop, ∀ {P : ℂ[X]} {x : Seq} {B : ℕ},
      Samples n P x → Bounded n B x → (B:ℝ) ≤ M * (n:ℝ)^γ → P.natDegree ≤ n →
      P.natDegree ≤ 1 ∨ (n:ℝ) - 4*n/logb 2 (logb 2 n) ≤ P.natDegree := by
  have he : ⌊γ⌋₊ = 1 := (Nat.floor_eq_iff (by linarith : 0 ≤ γ)).mpr (by
    simpa only [Nat.cast_one, one_add_one_eq_two] using And.intro hγ hγ')
  filter_upwards [fixed_power γ hM, compare_losses (264192 * ((1:ℝ)+2))] with n fx hl
  intro P x B hs hb hg hd
  have h := fx hs hb hg hd
  rw [he, Nat.cast_one] at h
  exact h.imp_right fun q => (sub_le_sub_left hl _).trans q

/-- Adding B to the Newton polynomial gives a rational interpolant with
values in the nonnegative integer range up to 2B. -/
theorem shifted_newton {n B : ℕ} {x : Seq} (hb : Bounded n B x) :
    ∃ Q : ℚ[X], Q.map (algebraMap ℚ ℂ) = newton n x + C (B:ℂ) ∧
      Q.natDegree = (newton n x).natDegree ∧
      ∀ i ≤ n, Q.eval (i:ℚ) = ((x i + (B:ℤ) : ℤ):ℚ) ∧ 0 ≤ x i + B ∧ x i + B ≤ 2*(B:ℤ) := by
  let Q : ℚ[X] := (∑ j ∈ Finset.range (n+1), C ((Δ_[1]^[j] x 0 : ℤ) : ℚ) *
    (C ((j.factorial:ℚ)⁻¹) * descPochhammer ℚ j)) + C (B:ℚ)
  let f := algebraMap ℚ ℂ
  have hf : Function.Injective f := f.injective
  have he : Q.map f = newton n x + C (B:ℂ) := by
    simp [Q, newton, binomial, Polynomial.map_sum, descPochhammer_map]
  refine ⟨Q, he, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hf, he, natDegree_add_C]
  · intro i hi
    have ha := hb i hi
    refine ⟨hf ?_, by omega, by omega⟩
    rw [← eval_map_apply, he, map_natCast, eval_add, eval_C, newton_samples n x i hi]
    simp

/-- The affine alternative at height n suffices on one residue. -/
theorem affine_on_slice {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k B : ℕ} {x : Seq},
      Vanishes 1 (k+1) n x → Bounded n B x → 2*B < n →
      (k:ℝ)+1 ≤ (1-ρ/2)*n → Vanishes 1 1 n x := by
  have hD := tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)
  have h : Tendsto (fun n : ℕ => 4/logb 2 (logb 2 n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hD.comp (hD.comp tendsto_natCast_atTop_atTop))
  filter_upwards [affine_gap (by norm_num : (0:ℝ) < 1) (le_refl 1) (by norm_num),
    h.eventually_lt_const (half_pos hρ)] with n fx hl
  intro k B x hz hb hn hk
  obtain ⟨Q,_,hd,he⟩ := shifted_newton hb
  let f := algebraMap ℚ ℂ
  let y : Seq := fun i => x i + B
  have hs : Samples n (Q.map f) y := by
    intro i hi
    rw [← map_natCast f i, eval_map_apply, (he i hi).1, map_intCast]
  have hy : Bounded n (2*B) y := by
    intro i hi
    obtain ⟨_,h₁,h₂⟩ := he i hi
    unfold y
    omega
  have hk' : (k:ℝ) ≤ n := by nlinarith [mul_nonneg hρ.le (Nat.cast_nonneg n)]
  have hd' : (Q.map f).natDegree = (newton n x).natDegree :=
    (natDegree_map_eq_of_injective f.injective Q).trans hd
  have hdeg := newton_degree hz
  have hg := fx hs hy (by rw [rpow_one, one_mul]; exact_mod_cast hn.le)
    (hd'.le.trans (hdeg.trans (by exact_mod_cast hk')))
  rw [hd'] at hg
  have ha : (newton n x).natDegree ≤ 1 := by
    apply hg.resolve_right
    have hh := mul_le_mul_of_nonneg_right hl.le (Nat.cast_nonneg n)
    rw [show 4/logb 2 (logb 2 n) * n = 4*n/logb 2 (logb 2 n) by ring] at hh
    have hdeg' : ((newton n x).natDegree:ℝ) ≤ k := by exact_mod_cast hdeg
    linarith
  have hc := newton_samples n x
  suffices e : (newton n x).natDegree ≤ 0 from hc.vanish e
  by_contra! hp
  have hne : newton n x ≠ 0 := by intro e; simp [e] at hp
  have e : (newton n x).natDegree = 1 := by omega
  have hh := hc.height_bound hne hb (h := n) (by omega) (by rw [e,mul_one])
  rw [e, pow_one, pow_one] at hh
  omega

/-- A second proof of the sufficient direction via the linear range [0,n].
Its length threshold depends only on the relative margin. -/
theorem period_via_affine {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ T : ℕ, ∀ {s N k B : ℕ} {c : Seq}, 0 < s → s*T ≤ N →
      (s:ℝ)*(k+1) ≤ (1-ρ)*N → Bounded N B c → s*(2*B+2) ≤ N+1 →
      Vanishes s (k+1) N c → Vanishes s 1 N c := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (affine_on_slice hρ)
  let T := L + 2 + ⌈4/ρ⌉₊
  have hT : (2:ℝ) ≤ T := by exact_mod_cast (show 2 ≤ T by unfold T; omega)
  have hT' : 4 ≤ ρ*T := by
    rw [mul_comm, ← div_le_iff₀ hρ]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4/ρ⌉₊ ≤ T by unfold T; omega))
  refine ⟨T+1, ?_⟩
  intro s N k B c hs hN hk hb hB hz
  apply Vanishes.of_slices hs
  intro r hr
  have hr' := hr.le.trans ((Nat.le_mul_of_pos_right s (Nat.succ_pos T)).trans hN)
  obtain ⟨ht,_,ha⟩ := residue_size hs hr hN hT hT' hρ hρ' hk
  apply hL _ ((show L ≤ T by unfold T; omega).trans ht) (hz.slice hr') (hb.slice hr') _ ha
  have hcount : s*(2*B+1)+s ≤ N+1 := by rw [← Nat.mul_succ]; exact hB
  apply (Nat.le_div_iff_mul_le hs).mpr
  rw [Nat.mul_comm]
  change s*(2*B+1) ≤ N-r
  omega

end PolynomialDegreeGaps
