module

public import PolynomialDegreeGaps.Progressions

/-! The exact number of samples needed to force a given period. -/
@[expose] public section
namespace PolynomialDegreeGaps
open scoped fwdDiff

/-- An affine sequence on the last residue class and zero on all others. -/
def last_progression (s B : ℕ) : Seq :=
  fun i => if i % s = s-1 then ((i/s:ℕ):ℤ) - B else 0

/-- Below the sample threshold, one short residue class prevents periodicity.
The construction works at every order at least two. -/
theorem period_obstruction {s a B N : ℕ} (hs : 0 < s) (ha : 2 ≤ a) (hN : 2*s ≤ N)
    (hB : N+1 < s*(2*B+2)) :
    Bounded N B (last_progression s B) ∧ Vanishes s a N (last_progression s B) ∧
    ¬ Vanishes s 1 N (last_progression s B) := by
  have step (i : ℕ) :
      Δ_[s] (last_progression s B) i = if i % s = s-1 then 1 else 0 := by
    simp only [fwdDiff, last_progression, Nat.add_mod_right, Nat.add_div_right _ hs]
    split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    unfold last_progression
    split
    · next he =>
        have hr := Nat.mod_add_div i s
        have hq : i / s ≤ 2*B := by
          by_contra! h
          have hp := Nat.mul_le_mul_left s (show 2*B+1 ≤ i/s by omega)
          rw [show 2*B+2 = (2*B+1)+1 by omega, Nat.mul_succ] at hB
          omega
        generalize i / s = q at hq ⊢
        omega
    · simp
  · intro i hi
    induction a, ha using Nat.le_induction generalizing i with
    | base =>
      change Δ_[s] (Δ_[s] (last_progression s B)) i = 0
      rw [fwdDiff, step, step, Nat.add_mod_right, sub_self]
    | succ a ha ih =>
      rw [Nat.mul_succ] at hi
      rw [Function.iterate_succ_apply', fwdDiff, ih _ (by omega), ih _ (by omega), sub_self]
  · intro hz
    have h := hz (s-1) (by rw [Nat.mul_one]; omega)
    change Δ_[s] (last_progression s B) (s-1) = 0 at h
    simp [step, Nat.mod_eq_of_lt (by omega : s-1 < s)] at h

/-- Uniformly in s, a and the height B, once N/s is large relative to the
fixed margin, the shortest residue class determines the precise threshold. -/
theorem forced_period_iff {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    ∃ T : ℕ, ∀ {s N a B : ℕ}, 0 < s → 0 < a → s*T ≤ N →
      (s:ℝ)*a ≤ (1-ρ)*N →
      ((∀ c : Seq, Bounded N B c → Vanishes s a N c → Vanishes s 1 N c) ↔
         a = 1 ∨ s*(2*B+2) ≤ N+1) := by
  obtain ⟨T,ht⟩ := period_of_count hρ hρ'
  refine ⟨max T 2, ?_⟩
  intro s N a B hs ha hN hk
  have hn : 2*s ≤ N := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left s (le_max_right T 2)).trans hN
  constructor
  · intro h
    by_contra! e
    obtain ⟨hb,hz,hnz⟩ := period_obstruction hs (show 2 ≤ a by omega) hn e.2
    exact hnz (h _ hb hz)
  · rintro (rfl|hB) c hb hz
    · exact hz
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
      rw [Nat.cast_succ] at hk
      exact ht hs ((Nat.mul_le_mul_left s (le_max_left T 2)).trans hN) hk hb hB hz

/-- The count test alone can fail for short sequences, even at equality. -/
theorem small_sample_failure :
    let c : Seq := fun i => [1,-1,-2,-2,-1,1].getD i 0
    (3:ℝ) = (1-2/5)*5 ∧ 1*(2*2+2) = (5:ℕ)+1 ∧
    Bounded 5 2 c ∧ Vanishes 1 3 5 c ∧ ¬ Vanishes 1 1 5 c := by
  refine ⟨by norm_num, rfl, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> decide
  · intro i hi
    have : i ≤ 2 := by omega
    interval_cases i <;> decide
  · intro hz
    have h := hz 0 (by decide)
    revert h
    decide

end PolynomialDegreeGaps
