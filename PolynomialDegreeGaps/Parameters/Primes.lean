module
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Finset.Card
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! A prime-rich short interval from the elementary Chebyshev estimates. -/
@[expose] public section
namespace PolynomialDegreeGaps.Params

open Finset Real

private lemma theta_increment {x L N : ℝ}
    (hL : 128 ≤ L) (hx : 64 * L^2 ≤ x) (hu : 64*x + 2 ≤ N) (hlog : log N = L) :
    4*x ≤ Chebyshev.theta (64*x) - Chebyshev.theta x := by
  have hxL : L ≤ x := by nlinarith
  have x1 : 1 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have hlow : (64*x-1)/2 ≤ (64*x-1)*log 2 := by
    nlinarith only [x1, log_two_gt_d9]
  have hiden : log 4 ≤ 3 := by
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have htop := (Chebyshev.theta_le_log4_mul_x hp.le).trans
    (mul_le_mul_of_nonneg_right hiden hp.le)
  have hsu : √(64*x)*L ≤ x := by
    apply le_of_sq_le_sq _ hp.le
    rw [mul_pow, sq_sqrt (by positivity), sq x]
    nlinarith only [mul_le_mul_of_nonneg_left hx hp.le]
  have hlog1 : log (64*x+2) ≤ L := hlog ▸ log_le_log (by positivity) hu
  have hlog2 : log (64*x) ≤ L :=
    hlog ▸ log_le_log (by positivity) (by linarith : 64*x ≤ N)
  have hlog3 := (mul_le_mul_of_nonneg_left hlog2 (sqrt_nonneg _)).trans hsu
  linarith only [x1, hxL, hlog1, hlog3, hlow, htop,
    Chebyshev.theta_ge' (by linarith : 1 ≤ 64*x)]

/-- Among the primes in (x,64x], some block of length H contains more
than L/128 primes. Here L is the logarithm of the large endpoint N. -/
theorem prime_window {x L N : ℝ} {H : ℕ}
    (hL : 128 ≤ L) (hx : 64 * L^2 ≤ x) (hu : 64*x + 2 ≤ N)
    (hlog : log N = L) (hH : L^2 ≤ (H:ℝ)) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p:ℝ) ≤ 64*x ∧
      L < 128 * (((Icc p (p+H)).filter Nat.Prime).card:ℝ) := by
  have hLp : 0 < L := by linarith
  have hxL : L ≤ x := by nlinarith
  have hx2 : L^2 ≤ x := by nlinarith
  have xp : 0 < x := hLp.trans_le hxL
  have hH' : 0 < (H:ℝ) := (by positivity : 0 < L^2).trans_le hH
  have hpH : 0 < H := by exact_mod_cast hH'
  let s := (Nat.primesLE ⌊64*x⌋₊) \ (Nat.primesLE ⌊x⌋₊)
  have hs (n : ℕ) (hn : n ∈ s) : n.Prime ∧ x < n ∧ (n:ℝ) ≤ 64*x := by
    obtain ⟨hmem,hnot⟩ := mem_sdiff.mp hn
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hmem
    exact ⟨hprime, lt_of_not_ge (fun h => hnot (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,hprime⟩)),
      (show (n:ℝ) ≤ ⌊64*x⌋₊ by exact_mod_cast hle).trans (Nat.floor_le (by positivity))⟩
  have hcnt : 4*x ≤ s.card*L := by
    have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊64*x⌋₊ := by
      intro n hn
      obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hn
      exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by linarith)),hprime⟩
    have hi := theta_increment hL hx hu hlog
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
      ← sum_sdiff hsub, add_sub_cancel_right] at hi
    refine hi.trans ?_
    rw [← nsmul_eq_mul]
    exact sum_le_card_nsmul s _ L fun n hn => hlog ▸
      log_le_log (xp.trans (hs n hn).2.1) ((hs n hn).2.2.trans (by linarith))
  let t := range (⌊64*x/H⌋₊ + 1)
  have htc : (t.card:ℝ) * L^2 ≤ 65*x := by
    simp only [t, card_range, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hq := (le_div_iff₀ hH').mp (Nat.floor_le (show 0 ≤ 64*x/H by positivity))
    linarith only [hq, hx2, mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg ⌊64*x/H⌋₊)]
  have hmap : ∀ a ∈ s, a / H ∈ t := by
    intro a ha
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    rw [le_div_iff₀ hH']
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self a H : (↑(a / H) : ℝ)*H ≤ a)
      (hs _ ha).2.2
  have hlt : t.card * ⌊L/128⌋₊ < s.card := by
    have hlt' : (t.card:ℝ) * ⌊L/128⌋₊ < s.card := by
      apply lt_of_mul_lt_mul_right _ hLp.le
      calc
        _ ≤ (t.card:ℝ) * (L/128) * L := by gcongr; exact Nat.floor_le (by positivity)
        _ < _ := by linarith only [htc, xp, hcnt]
    exact_mod_cast hlt'
  obtain ⟨y, _, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hlt
  let U := s.filter (fun n => n / H = y)
  have hn : U.Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt hy)
  let p := U.min' hn
  have hp : p ∈ U := min'_mem _ _
  obtain ⟨hmem, hdiv⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂,h₃⟩ := hs p hmem
  refine ⟨p,h₁,h₂,h₃,?_⟩
  have hsub : U ⊆ (Icc p (p+H)).filter Nat.Prime := by
    intro n hu'
    obtain ⟨hmem',hdiv'⟩ := mem_filter.mp hu'
    have hlow : p ≤ n := min'_le U n hu'
    have hdiff := Nat.lt_mul_div_succ n hpH
    rw [hdiv', ← hdiv, mul_add, mul_one, mul_comm H (p / H)] at hdiff
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hlow, hdiff.le.trans
      (Nat.add_le_add_right (Nat.div_mul_le_self p H) H)⟩, (hs n hmem').1⟩
  have hsmall : ⌊L/128⌋₊ < ((Icc p (p+H)).filter Nat.Prime).card :=
    hy.trans_le (card_le_card hsub)
  have hnot := mt Nat.le_floor hsmall.not_ge
  linarith only [lt_of_not_ge hnot]

end PolynomialDegreeGaps.Params
