module

public import PolynomialDegreeGaps.Fixed

/-! Uniform rigidity for powers of a stride difference on finite words. -/
@[expose] public section
namespace PolynomialDegreeGaps
open Real Filter Topology Polynomial
open scoped fwdDiff

variable {N k d s r T : ℕ} {M ρ γ : ℝ} {c : Seq}

theorem low_of_margin (γ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop, ∀ {k B : ℕ} {x : Seq},
      Vanishes 1 (k+1) n x → Bounded n B x → (B:ℝ) ≤ M * (n:ℝ)^γ →
      (k:ℝ)+1 ≤ (1-ρ/2)*n → (newton n x).natDegree ≤ ⌊γ⌋₊ := by
  let C := 264192 * ((⌊γ⌋₊:ℝ)+2)
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun n : ℕ => C * (log (log n) / log n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).const_mul C
  filter_upwards [fixed_power γ hM, hh.eventually_lt_const (half_pos hρ)] with n fx he
  intro k B x hz hb hg hk
  have hd := newton_degree hz
  have hs := mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg n)
  have ht : (k:ℝ) ≤ n := by nlinarith [mul_nonneg hρ.le (Nat.cast_nonneg n)]
  apply (fx (newton_samples n x) hb hg (hd.trans (by exact_mod_cast ht))).resolve_right
  change ¬ (n:ℝ) - C * n * log (log n) / log n ≤ (newton n x).natDegree
  rw [show C * n * log (log n) / log n = C * (log (log n) / log n) * n by ring]
  have hd' : ((newton n x).natDegree:ℝ) ≤ k := by exact_mod_cast hd
  linarith

/-- Residue r is recorded from its first element, indexed by zero. -/
def slice (s r : ℕ) (c : Seq) : Seq := fun j => c (r+s*j)

theorem slice_diff (s r d i : ℕ) (c : Seq) :
    Δ_[1]^[d] (slice s r c) i = Δ_[s]^[d] c (r+s*i) := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Nat.mul_succ, Nat.add_assoc]

theorem Vanishes.slice (hz : Vanishes s d N c) (hr : r ≤ N) :
    Vanishes 1 d ((N-r)/s) (slice s r c) := by
  intro i hi
  rw [slice_diff]
  rw [Nat.one_mul] at hi
  have he := (Nat.mul_le_mul_left s hi).trans (Nat.mul_div_le (N-r) s)
  rw [Nat.mul_add] at he
  exact hz _ (by omega)

theorem Bounded.slice {B : ℕ} (hb : Bounded N B c) (hr : r ≤ N) :
    Bounded ((N-r)/s) B (slice s r c) := by
  intro i hi
  have he := (Nat.mul_le_mul_left s hi).trans (Nat.mul_div_le (N-r) s)
  exact hb _ (by omega)

/-- All residues have enough usable indices, including the shortest ones. -/
theorem residue_size (hs : 0 < s) (hr : r < s) (hn : s*(T+1) ≤ N)
    (hT : (2:ℝ) ≤ T) (hT' : 4 ≤ ρ*T) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hk : (s:ℝ)*(k+1) ≤ (1-ρ)*N) :
    let n := (N-r)/s
    T ≤ n ∧ (N:ℝ)/s ≤ 2*n ∧ (k:ℝ)+1 ≤ (1-ρ/2)*n := by
  let n := (N-r)/s
  have hlow : T ≤ n := by
    rw [Nat.mul_succ] at hn
    exact (Nat.le_div_iff_mul_le hs).mpr (by rw [Nat.mul_comm]; omega)
  have hu : N < s*(n+2) := by
    have e := Nat.lt_mul_div_succ (N-r) hs
    rw [Nat.mul_succ,show n = (N-r)/s from rfl]
    omega
  have hl : (T:ℝ) ≤ n := by exact_mod_cast hlow
  have hsu : 0 < (s:ℝ) := by positivity
  have hw : (N:ℝ)/s ≤ n+2 := by
    rw [div_le_iff₀ hsu, mul_comm]
    exact_mod_cast hu.le
  refine ⟨hlow, hw.trans (by linarith), ?_⟩
  have h1 : (k:ℝ)+1 ≤ (1-ρ)*((N:ℝ)/s) := by
    rw [← mul_div_assoc,le_div_iff₀ hsu,mul_comm]
    exact hk
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hw (by linarith))
  have h3 := hT'.trans (mul_le_mul_of_nonneg_left hl hρ.le)
  change (k:ℝ)+1 ≤ (1-ρ/2)*n
  linarith

theorem Vanishes.of_slices (hs : 0 < s)
    (hz : ∀ r < s, Vanishes 1 d ((N-r)/s) (PolynomialDegreeGaps.slice s r c)) :
    Vanishes s d N c := by
  intro i hi
  have hm := Nat.mod_add_div i s
  have he := hz (i%s) (Nat.mod_lt _ hs) (i/s)
  rw [slice_diff, hm] at he
  apply he
  rw [Nat.one_mul, Nat.le_div_iff_mul_le hs, Nat.mul_comm, Nat.mul_add]
  omega

/-- The lower bound on N/s is independent of s. -/
theorem stride_rigidity (hγ : 0 ≤ γ) (hM : 0 < M) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ T : ℕ, ∀ {s N k B : ℕ} {c : Seq}, 0 < s → s*T ≤ N →
      (s:ℝ)*(k+1) ≤ (1-ρ)*N → Bounded N B c → (B:ℝ) ≤ M*((N:ℝ)/s)^γ →
      Vanishes s (k+1) N c →
      (∀ r < s, (newton ((N-r)/s) (slice s r c)).natDegree ≤ ⌊γ⌋₊) ∧
      Vanishes s (⌊γ⌋₊+1) N c := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (low_of_margin γ
    (show 0 < M*(2:ℝ)^γ by positivity) hρ)
  let T := L + 2 + ⌈4/ρ⌉₊
  have hT : (2:ℝ) ≤ T := by exact_mod_cast (show 2 ≤ T by unfold T; omega)
  have hT' : 4 ≤ ρ*T := by
    rw [mul_comm, ← div_le_iff₀ hρ]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈4/ρ⌉₊ ≤ T by unfold T; omega))
  refine ⟨T+1, ?_⟩
  intro s N k B c hs hN hk hb hB hz
  have hN' : s ≤ N := (Nat.le_mul_of_pos_right s (Nat.succ_pos T)).trans hN
  have low (r : ℕ) (hr : r < s) :
      (newton ((N-r)/s) (slice s r c)).natDegree ≤ ⌊γ⌋₊ := by
    have hr' := hr.le.trans hN'
    obtain ⟨h1,h2,h3⟩ := residue_size hs hr hN hT hT' hρ hρ' hk
    refine hL _ ((show L ≤ T by unfold T; omega).trans h1) (hz.slice hr') (hb.slice hr') ?_ h3
    rw [mul_assoc, ← mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    exact hB.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h2 hγ) hM.le)
  exact ⟨low, Vanishes.of_slices hs fun r hr => (newton_samples _ _).vanish (low r hr)⟩

/-- The height test excludes a nonconstant affine polynomial on each residue. -/
theorem period_of_count (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ T : ℕ, ∀ {s N k B : ℕ} {c : Seq}, 0 < s → s*T ≤ N →
      (s:ℝ)*(k+1) ≤ (1-ρ)*N → Bounded N B c → s*(2*B+2) ≤ N+1 →
      Vanishes s (k+1) N c → Vanishes s 1 N c := by
  obtain ⟨T,ht⟩ := stride_rigidity (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 1) hρ hρ'
  refine ⟨T, ?_⟩
  intro s N k B c hs hN hk hb hB hz
  have hcount : s * (2*B+1) + s ≤ N+1 := by rw [← Nat.mul_succ]; exact hB
  have hfit : s * (2*B+1) ≤ N := by omega
  have hg : (B:ℝ) ≤ 1*((N:ℝ)/s)^(1:ℝ) := by
    rw [Real.rpow_one, one_mul, le_div_iff₀ (by positivity : 0 < (s:ℝ)), mul_comm]
    exact_mod_cast (Nat.mul_le_mul_left s (show B ≤ 2*B+1 by omega)).trans hfit
  have hlow := (ht hs hN hk hb hg hz).1
  apply Vanishes.of_slices hs
  intro r hr
  let n := (N-r)/s
  have hw : 2*B < n := by
    apply (Nat.le_div_iff_mul_le hs).mpr
    rw [Nat.mul_comm]
    change s * (2*B+1) ≤ N-r
    omega
  let P := newton n (slice s r c)
  have hd : P.natDegree ≤ 1 := by simpa [P, n] using hlow r hr
  have hc : Samples n P (slice s r c) := newton_samples _ _
  suffices he : P.natDegree ≤ 0 from hc.vanish he
  by_contra! hp
  have hne : P ≠ 0 := by intro e; simp [e] at hp
  have he : P.natDegree = 1 := by omega
  have hr' := hr.le.trans ((Nat.le_mul_of_pos_right s (by omega : 0 < 2*B+1)).trans hfit)
  have h := hc.height_bound hne (hb.slice hr') (h := n) (by omega) (by rw [he,mul_one])
  rw [he, pow_one, pow_one] at h
  omega

/-- A sufficient condition written in terms of the last index. -/
theorem small_period (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ T : ℕ, ∀ {s N k B : ℕ} {c : Seq}, 0 < s → s*T ≤ N →
      (s:ℝ)*(k+1) ≤ (1-ρ)*N → Bounded N B c → s*(2*B+2) ≤ N →
      Vanishes s (k+1) N c → Vanishes s 1 N c := by
  obtain ⟨T,ht⟩ := period_of_count hρ hρ'
  refine ⟨T, ?_⟩
  intro s N k B c hs hN hk hb hB hz
  exact ht hs hN hk hb (hB.trans (Nat.le_succ _)) hz

/-- The step-one obstruction at exactly half the length parameter. -/
theorem linear_boundary (B : ℕ) (hB : 2 ≤ B) :
    let c : Seq := fun j => (j:ℤ)-B
    2 ≤ (2*B:ℝ)/2 ∧ Bounded (2*B) B c ∧ Vanishes 1 2 (2*B) c ∧ ¬ Vanishes 1 1 (2*B) c := by
  refine ⟨by linarith [show (2:ℝ) ≤ B by exact_mod_cast hB],?_,?_,?_⟩
  · intro i hi
    dsimp
    omega
  · intro i _
    simp [Function.iterate_succ_apply', fwdDiff]
  · intro hz
    have := hz 0 (by omega)
    simp [fwdDiff] at this

end PolynomialDegreeGaps
