module

public import PolynomialDegreeGaps.Parameters.Primes
public import PolynomialDegreeGaps.Lift

/-! Elementary logarithmic estimates for the two endpoints of the degree gap. -/

@[expose] public section
namespace PolynomialDegreeGaps.Params

open Real

variable {N B k p l d m H : ℕ} {L : ℝ}

private lemma log_bounds (hL : 128 ≤ L) : 1 ≤ log L ∧ 8 * log L < L := by
  have pos : 0 < L := by linarith
  constructor
  · exact (le_log_iff_exp_le pos).mpr (exp_one_lt_three.le.trans (by linarith))
  · have h := log_le_sub_one_of_pos (by positivity : 0 < L / 16)
    rw [log_div pos.ne' (by norm_num), show (16 : ℝ) = 2^4 by norm_num, log_pow] at h
    norm_num at h
    linarith only [log_two_lt_d9, hL, h]

theorem log_scale (hL : 128 ≤ L) (hN : log (N : ℝ) = L) :
    1 ≤ log L ∧ 8 * log L < L ∧ L^7 ≤ N := by
  obtain ⟨ht, ht'⟩ := log_bounds hL
  refine ⟨ht, ht', ?_⟩
  have n : 0 < N := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, log_zero] at hN
    linarith
  have : 0 < L := by linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [hN, log_pow]
  norm_num
  linarith

/-- The logarithm of the finite lifting threshold is strictly smaller
than the available prime power. -/
theorem threshold_lt (hL : 128 ≤ L) (hB : 0 < B) (hl : 1 ≤ l)
    (hp : 0 < p) (hp' : L - log L ≤ log p)
    (hb : log B ≤ l * L / 2) (hh : 1 + (H:ℝ) ≤ L^3)
    (hm : 128 * (size d l : ℝ) * log L ≤ L) :
    threshold d l H (2^d*B) < p^(l+1) := by
  obtain ⟨ht, ht'⟩ := log_bounds hL
  have lp : (1:ℝ) ≤ l := by exact_mod_cast hl
  have lpos : 0 < (l:ℝ) := by linarith
  have pos : 0 < L := by linarith
  let m := size d l
  have mpos : 0 < m := by unfold m size; positivity
  have mp : (1:ℝ) ≤ m := by exact_mod_cast mpos
  have md : (d:ℝ) ≤ m := by
    exact_mod_cast ((Nat.le_succ d).trans (Nat.le_mul_of_pos_left (d+1) (Nat.succ_pos l)))
  have mL : (m:ℝ) ≤ L := by
    change 128 * (m:ℝ) * log L ≤ L at hm
    nlinarith only [hm, mp, ht]
  have ml := log_le_log (by positivity : 0 < (m:ℝ)) mL
  have hH := log_le_log (by positivity) hh
  rw [log_pow] at hH
  norm_num at hH
  have hfac : threshold d l H (2^d*B) ≤
      m * m^m * (1+H)^(l*(m+1)) * (2^d*B) := by
    unfold threshold
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.factorial_le_pow m)))
  refine hfac.trans_lt ?_
  suffices (m:ℝ) * m^m * (1+H)^(l*(m+1)) * (2^d*B) < (p:ℝ)^(l+1) by
    exact_mod_cast this
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  push_cast
  have h1 : ((m:ℝ)+1)*log m ≤ (2*m)*log L :=
    mul_le_mul (by linarith) ml (log_nonneg mp) (by positivity)
  have h2 : (l:ℝ) * (m+1) * log (1+(H:ℝ)) ≤ l * (2*m) * (3*log L) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) lpos.le) hH
      (log_nonneg (by simp)) (by positivity)
  have h3 : (d:ℝ) * log 2 ≤ m * log L :=
    mul_le_mul md (by linarith only [log_two_lt_d9,ht])
      (log_nonneg (by norm_num)) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right lp (show 0 ≤ (m:ℝ)*log L by positivity)
  change 128 * (m:ℝ) * log L ≤ L at hm
  linarith only [h1, h2, h3, h4, hb, hp', ht', mul_le_mul_of_nonneg_left hm lpos.le,
    mul_le_mul_of_nonneg_left hp' lpos.le, mul_lt_mul_of_pos_left ht' lpos,
    mul_pos lpos pos, pos]

/-- Once the degree is at most the sixth power of the logarithm, the
largest admissible stride gives the lower endpoint. -/
theorem small_degree (hL : 128 ≤ L) (hN : log (N:ℝ) = L) (hB : 0 < B)
    (hk : k ≤ N) (hsmall : (k:ℝ) ≤ L^6)
    (hstep : ∀ h : ℕ, 0 < h → h*k ≤ N → h^k ≤ 2^k * B) :
    (k:ℝ) ≤ log B / (L - 8 * log L) := by
  obtain ⟨ht,ht'⟩ := log_bounds hL
  rw [le_div_iff₀ (by linarith : 0 < L - 8 * log L)]
  rcases k.eq_zero_or_pos with hk0|hk0
  · simpa [hk0] using log_natCast_nonneg B
  let h := N/k
  have hp : 0 < h := Nat.div_pos hk hk0
  have Np : 0 < N := hk0.trans_le hk
  have step : (h:ℝ)^k ≤ 2^k * (B:ℝ) := by
    exact_mod_cast hstep h hp (Nat.div_mul_le_self N k)
  have hs := log_le_log (by positivity) step
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hs
  have hNk : (N:ℝ) ≤ k * (2*h) := by
    exact_mod_cast (Nat.lt_mul_div_succ N hk0).le.trans
      (Nat.mul_le_mul_left k (show N/k+1 ≤ 2*h from by change h+1 ≤ 2*h; omega))
  have hn := log_le_log (by positivity) hNk
  rw [hN, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hn
  have hkL := log_le_log (by positivity) hsmall
  rw [log_pow] at hkL
  norm_num at hkL
  have hi : L - 8 * log L ≤ log h - log 2 := by
    linarith only [hkL, hn, ht, log_two_lt_d9]
  linarith only [hs, mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg k)]

end PolynomialDegreeGaps.Params
