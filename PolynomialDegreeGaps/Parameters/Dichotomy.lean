module

public import PolynomialDegreeGaps.Parameters.Selection
public import PolynomialDegreeGaps.Gap

/-! A uniform degree gap for polynomials taking small integer values on
a finite interval. Both constants and the starting point are absolute. -/

@[expose] public section
namespace PolynomialDegreeGaps

open Polynomial Real Filter Finset

/-- Explicit form of the degree dichotomy. The same constants work for
every positive integer height bound, irrespective of its growth rate. -/
theorem degree_dichotomy_of_log {N : ℕ} (hL : 128 ≤ log (N:ℝ))
    {P : ℂ[X]} {c : Seq} {B : ℕ} (hc : Samples N P c) (hP : P ≠ 0)
    (hb : Bounded N B c) (hB : 0 < B) (hk : P.natDegree ≤ N) :
    (P.natDegree:ℝ) ≤ log B / (log N - 8 * log (log N)) ∨
      (N:ℝ) - 264192 * (1 + log B / log N) * N * log (log N) / log N ≤ P.natDegree := by
  apply or_iff_not_imp_right.mpr
  intro h
  obtain ⟨d,l,p,H,hs,hp,hdegree,ht,hw,hdelay⟩ :=
    Params.parameters hL rfl hB hk (lt_of_not_ge h)
  have hpr (r : ℕ) (hr : r ∈ (Icc p (p+H)).filter Nat.Prime) :
      Nat.Prime r ∧ p ≤ r ∧ r ≤ p+H :=
    ⟨(mem_filter.mp hr).2, mem_Icc.mp (mem_filter.mp hr).1⟩
  have hd := finite_gap hc hP hb hs hpr hp hdegree ht hw
  have hsmall : (P.natDegree:ℝ) ≤ 2*delay d l H := by exact_mod_cast hd.le
  exact Params.small_degree hL rfl hB hk (hsmall.trans hdelay)
    (fun _ hh hw' => hc.height_bound hP hb hh hw')

/-- The asymptotic form, uniform in the polynomial, samples and height. -/
theorem degree_dichotomy :
    ∀ᶠ N : ℕ in atTop, ∀ {P : ℂ[X]} {c : Seq} {B : ℕ},
      Samples N P c → P ≠ 0 → Bounded N B c → 0 < B → P.natDegree ≤ N →
      (P.natDegree:ℝ) ≤ log B / (log N - 8 * log (log N)) ∨
      (N:ℝ) - 264192 * (1 + log B / log N) * N * log (log N) / log N ≤ P.natDegree := by
  have h : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact (h.eventually (eventually_ge_atTop 128)).mono fun _ hL => @degree_dichotomy_of_log _ hL

end PolynomialDegreeGaps
