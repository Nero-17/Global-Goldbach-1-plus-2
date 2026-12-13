import WDefs

namespace Ideal

private theorem cancel_sq {q r : ℕ} (hq : q.Prime)
    (h : q ^ 2 ∣ q * r) : q ∣ r := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ hq.ne_zero
  simpa only [pow_two, mul_assoc] using hk

theorem good_data {m : ℕ} (hg : good m) :
    2 ≤ m ∧ (repeatedFactors m).card = 0 ∧ m.primeFactors.card ≤ 2 := by
  rcases hg with hm | ⟨q, r, hq, hr, hlt, rfl⟩
  · have sub : m.primeFactors ⊆ ({m} : Finset ℕ) := by
      intro p hp
      obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp' hm).mp hd)
    refine ⟨hm.two_le, ?_, (Finset.card_le_card sub).trans (by simp)⟩
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpm, hs⟩ := Finset.mem_filter.mp hp
    have eq : p = m := Finset.mem_singleton.mp (sub hpm)
    subst p
    have hd : m ∣ 1 := cancel_sq hm (by simpa using hs)
    exact hm.ne_one (Nat.dvd_one.mp hd)
  · have sub : (q*r).primeFactors ⊆ ({q, r} : Finset ℕ) := by
      intro p hp
      obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact (hp'.dvd_mul.mp hd).imp (Nat.prime_dvd_prime_iff_eq hp' hq).mp
        (Nat.prime_dvd_prime_iff_eq hp' hr).mp
    refine ⟨hq.two_le.trans (Nat.le_mul_of_pos_right _ hr.pos), ?_,
      (Finset.card_le_card sub).trans (by simp [hlt.ne])⟩
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hpm, hs⟩ := Finset.mem_filter.mp hp
    have hor := sub hpm
    rw [Finset.mem_insert, Finset.mem_singleton] at hor
    rcases hor with rfl | rfl
    · exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hq hr).mp (cancel_sq hq hs))
    · rw [mul_comm] at hs
      exact hlt.ne' ((Nat.prime_dvd_prime_iff_eq hr hq).mp (cancel_sq hr hs))

#print axioms good_data
end Ideal

