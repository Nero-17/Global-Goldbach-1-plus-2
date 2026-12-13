import WDefs

namespace Ideal
open scoped Classical

theorem count_first_primes (N : ℕ)
    (h : (N : ℝ) / (4*10^11 * Real.log N ^ 2) ≤
      (((Finset.Icc 2 N).filter fun m => (N-m).Prime ∧ good m ∧ big N m).card : ℝ)) :
    (N : ℝ) / (4*10^11 * Real.log N ^ 2) ≤
      (((Finset.Icc 2 N).filter fun p => p.Prime ∧
        ((N-p).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ N-p = q*r) ∧
        (∃ q : ℕ, q.Prime ∧ q ∣ N-p ∧ N^3 < q^10)).card : ℝ) := by
  apply h.trans
  apply Nat.cast_le.mpr
  apply Finset.card_le_card_of_injOn (fun m => N-m)
  · intro m hm
    obtain ⟨hi, hp, hg, hb⟩ := Finset.mem_filter.mp hm
    have hle := (Finset.mem_Icc.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.sub_le _ _⟩,
      hp, by rw [Nat.sub_sub_self hle]; exact ⟨hg,hb⟩⟩
  · intro a ha b hb he
    have h₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    have h₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    change N-a = N-b at he
    omega

#print axioms count_first_primes
end Ideal
