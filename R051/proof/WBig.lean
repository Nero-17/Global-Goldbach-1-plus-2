import WDefs

namespace Ideal

theorem big_of_good {N m : ℕ} (hg : good m) (h : N^3 < m^5) : big N m := by
  rcases hg with hm | ⟨q, r, _, hr, hqr, rfl⟩
  · refine ⟨m, hm, dvd_refl m, h.trans_le ?_⟩
    have hmsq : m ≤ m ^ 2 := by
      rw [pow_two]
      simpa using Nat.mul_le_mul_left m hm.one_le
    calc
      m ^ 5 ≤ (m ^ 2) ^ 5 := Nat.pow_le_pow_left hmsq 5
      _ = m ^ 10 := by rw [← pow_mul]
  · refine ⟨r, hr, ⟨q, Nat.mul_comm q r⟩, h.trans_le ?_⟩
    calc
      (q * r) ^ 5 ≤ (r * r) ^ 5 := Nat.pow_le_pow_left (Nat.mul_le_mul_right r hqr.le) 5
      _ = r ^ 10 := by rw [← pow_two, ← pow_mul]

end Ideal
