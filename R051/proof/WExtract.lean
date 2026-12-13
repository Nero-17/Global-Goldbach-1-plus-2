import WDefs

namespace Ideal

theorem good_extract {m : ℕ} (hm : 2 ≤ m)
    (hr : (repeatedFactors m).card = 0) (hc : m.primeFactors.card ≤ 2) :
    good m := by
  have hm0 : m ≠ 0 := by omega
  have mem : ∀ {q : ℕ}, q.Prime → q ∣ m → q ∈ m.primeFactors :=
    fun hq hd => Nat.mem_primeFactors.mpr ⟨hq, hd, hm0⟩
  have nosq : ∀ {q : ℕ}, q.Prime → q ^ 2 ∣ m → False := by
    intro q hq hd
    have hdiv : q ∣ m := dvd_trans (by rw [sq]; exact dvd_mul_right q q) hd
    have hin : q ∈ repeatedFactors m := Finset.mem_filter.mpr ⟨mem hq hdiv, hd⟩
    simp [Finset.card_eq_zero.mp hr] at hin
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨a, ha⟩ := hqm
  by_cases ha1 : a = 1
  · left
    simpa [ha, ha1] using hq
  obtain ⟨r, hpr, hra⟩ := Nat.exists_prime_and_dvd ha1
  obtain ⟨b, hb⟩ := hra
  have hprod : m = q * (r * b) := by rw [ha, hb]
  have hqr : q ≠ r := by
    intro he
    exact nosq hq ⟨b, by rw [hprod, ← he, sq, mul_assoc]⟩
  by_cases hb1 : b = 1
  · right
    have h : m = q * r := by simpa [hb1] using hprod
    rcases lt_or_gt_of_ne hqr with hlt | hgt
    · exact ⟨q, r, hq, hpr, hlt, h⟩
    · exact ⟨r, q, hpr, hq, hgt, h.trans (mul_comm q r)⟩
  obtain ⟨s, hs, hsb⟩ := Nat.exists_prime_and_dvd hb1
  obtain ⟨c, hbc⟩ := hsb
  have hfull : m = q * (r * (s * c)) := by rw [hprod, hbc]
  have hqs : q ≠ s := by
    intro he
    exact nosq hq ⟨r * c, by rw [hfull, ← he, sq]; ac_rfl⟩
  have hrs : r ≠ s := by
    intro he
    exact nosq hpr ⟨q * c, by rw [hfull, ← he, sq]; ac_rfl⟩
  have hsub : ({q, r, s} : Finset ℕ) ⊆ m.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with ht | ht | ht
    · rw [ht]
      exact mem hq ⟨a, ha⟩
    · rw [ht]
      exact mem hpr ⟨q * b, by rw [hprod]; ac_rfl⟩
    · rw [ht]
      exact mem hs ⟨q * r * c, by rw [hfull]; ac_rfl⟩
  have hcard := (Finset.card_le_card hsub).trans hc
  simp [hqr, hqs, hrs] at hcard

end Ideal
