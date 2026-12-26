module

public import PolynomialDegreeGaps.Parameters.Estimates

/-! A simultaneous choice of the base stride, difference order, lifting
depth and prime cluster, with an explicit bound for the total delay. -/

@[expose] public section
namespace PolynomialDegreeGaps.Params

open Real Finset

variable {N B k p l d H : ℕ} {L x : ℝ}

private lemma grid_bound (hL : 128 ≤ L) (hl : 1 ≤ l)
    (hx : 0 < x) (hxN : x ≤ N) (he : x*L = 1024*l*log L*N)
    (hd : (d:ℝ)*x ≤ 2*N) :
    128 * (size d l : ℝ) * log L ≤ L := by
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have ht' : 0 < log L := log_pos (by linarith)
  have hd' : ((d:ℝ)+1)*x ≤ 3*N := by linarith only [hd,hxN]
  have hc : (size d l : ℝ) * x ≤ 2*l*(3*N) := by
    unfold size
    push_cast
    rw [mul_assoc]
    exact mul_le_mul (by linarith) hd' (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ hx
  linarith only [he, mul_le_mul_of_nonneg_right hc ht'.le,
    show 0 ≤ (l:ℝ)*log L*N by positivity]

private lemma delay_bound (hL : 128 ≤ L) (ht : 1 ≤ log L)
    (hm : 128 * (size d l : ℝ) * log L ≤ L) (hh : 1 + (H:ℝ) ≤ L^3) :
    (2:ℝ)*delay d l H + d*H ≤ L^6 := by
  have pos : 0 < L := by linarith
  have mpos : 0 < size d l := by unfold size; positivity
  have mp : (1:ℝ) ≤ size d l := by exact_mod_cast mpos
  have md : (d:ℝ) ≤ size d l := by
    exact_mod_cast ((Nat.le_succ d).trans (Nat.le_mul_of_pos_left (d+1) (Nat.succ_pos l)))
  have mL : (size d l:ℝ) ≤ L := by nlinarith only [hm, ht, mp]
  have hsmall : (d:ℝ)*H ≤ delay d l H := by
    unfold delay
    rw [Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) mp) (by positivity)
  have hdl : (delay d l H:ℝ) ≤ L^5 := by
    unfold delay
    rw [Nat.cast_mul, Nat.cast_mul]
    calc
      _ ≤ L * L * L^3 := by
        have := md.trans mL
        have : (H:ℝ) ≤ L^3 := by linarith
        gcongr
      _ = _ := by ring
  linarith only [hsmall, hdl, mul_le_mul_of_nonneg_right (show 3 ≤ L by linarith)
    (show 0 ≤ L^5 by positivity)]

/-- Parameters for the finite gap criterion below the upper endpoint. -/
theorem parameters (hL : 128 ≤ L) (hN : log (N:ℝ) = L) (hB : 0 < B)
    (hk : k ≤ N)
    (hgap : (k:ℝ) < N - 264192 * (1 + log B / L) * N * log L / L) :
    ∃ d l p H : ℕ,
      size d l ≤ ((Icc p (p+H)).filter Nat.Prime).card ∧ 0 < p ∧ k < d*p ∧
      threshold d l H (2^d*B) < p^(l+1) ∧
      2*delay d l H + p + d*(p+H) ≤ N+1 ∧
      (2:ℝ)*delay d l H ≤ L^6 := by
  obtain ⟨ht,_,hbig⟩ := log_scale hL hN
  have pos : 0 < L := by linarith
  have Np : 0 < (N:ℝ) := lt_of_lt_of_le (by positivity) hbig
  have tp : 0 < log L := by linarith
  let l := ⌊2 * log B / L⌋₊ + 1
  have hl : 1 ≤ l := Nat.succ_pos _
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hlb : log B ≤ l * L / 2 := by
    have h : 2 * log B / L < l := by
      simpa only [l,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (2 * log B / L)
    linarith only [(div_lt_iff₀ pos).mp h]
  have hlu : (l:ℝ) ≤ 2 * (1 + log B / L) := by
    dsimp only [l]
    push_cast
    have hn := log_natCast_nonneg B
    have hf := Nat.floor_le (by positivity : 0 ≤ 2 * log B / L)
    rw [mul_div_assoc] at hf ⊢
    linarith only [hf]
  let x : ℝ := 1024*l*log L*N / L
  have he : x*L = 1024*l*log L*N := div_mul_cancel₀ _ pos.ne'
  have hNx : (N:ℝ) ≤ x*L := by
    rw [he]
    have hh := one_le_mul_of_one_le_of_one_le hl' ht
    exact le_mul_of_one_le_left Np.le (by linarith only [hh])
  have hx : L^6 ≤ x := by
    apply le_of_mul_le_mul_right _ pos
    rw [← pow_succ]
    exact hbig.trans hNx
  have xp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hkx : (k:ℝ) + 129*x ≤ N := by
    have h : 129*x ≤ 264192 * (1 + log B / L) * N * log L / L := by
      rw [le_div_iff₀ pos, mul_assoc, he]
      linarith only [mul_le_mul_of_nonneg_right hlu (show 0 ≤ log L*N by positivity)]
    linarith only [hgap,h]
  have hxN : x ≤ N := by linarith only [xp,hkx,Nat.cast_nonneg (α := ℝ) k]
  have hpow : 64*L^2 ≤ x := by
    calc
      _ ≤ L*L^2 := by gcongr; linarith
      _ = L^3 := by ring
      _ ≤ L^6 := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ x := hx
  have hu : 64*x+2 ≤ N := by
    have hsq : 1 ≤ L^2 := one_le_pow₀ (by linarith)
    linarith only [hpow,hsq,hkx,Nat.cast_nonneg (α := ℝ) k]
  let H := ⌈L^2⌉₊
  have hh : 1 + (H:ℝ) ≤ L^3 := by
    have hsq : 1 ≤ L^2 := one_le_pow₀ (by linarith)
    have had : (H:ℝ) < L^2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [had,hsq,mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  obtain ⟨p, hprime, hxp, hpx, hs⟩ := prime_window hL hpow hu hN (Nat.le_ceil (L^2))
  have hp := hprime.pos
  let d := k/p + 1
  have hkd : k < d*p := by rw [mul_comm]; exact Nat.lt_mul_div_succ k hp
  have hdp : (d:ℝ)*p ≤ k+p := by
    have h : d*p ≤ k+p := by
      rw [show d = k/p+1 from rfl, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self k p) _
    exact_mod_cast h
  have hd : (d:ℝ)*x ≤ 2*N := by
    have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
    linarith only [hdp, hk', hpx, hu, mul_le_mul_of_nonneg_left hxp.le (Nat.cast_nonneg d)]
  have hm := grid_bound hL hl xp hxN he hd
  have hdelay := delay_bound hL ht hm hh
  refine ⟨d,l,p,H,?_,hp,hkd,?_,?_,?_⟩
  · have hc : (size d l:ℝ) ≤ ((Icc p (p+H)).filter Nat.Prime).card := by
      linarith only [hm,hs,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (size d l))]
    exact_mod_cast hc
  · apply threshold_lt hL hB hl hp _ hlb hh hm
    have hr := log_le_log Np (hNx.trans (mul_le_mul_of_nonneg_right hxp.le pos.le))
    rw [hN, log_mul (by positivity) pos.ne'] at hr
    linarith only [hr]
  · have hw : 2*(delay d l H:ℝ) + p + d*(p+H) ≤ N := by
      linarith only [hdelay,hx,hkx,hpx,hdp]
    exact Nat.le_succ_of_le (by exact_mod_cast hw)
  · linarith only [hdelay,show 0 ≤ (d:ℝ)*H by positivity]

end PolynomialDegreeGaps.Params
