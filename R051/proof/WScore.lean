import WDefs

namespace Ideal

theorem weight_lower (N m : ℕ) : -1 ≤ weight N m := by
  unfold weight score
  split_ifs <;> omega

theorem weight_no_loss {N m : ℕ} (h : N < m^2) : 0 ≤ weight N m := by
  unfold weight score
  split_ifs <;> omega

theorem weight_large {N m : ℕ} (h : N^3 < m^5) : 0 ≤ weight N m := by
  apply weight_no_loss
  by_contra! hle
  have hm : 1 ≤ m := by
    by_contra! hm
    have hz : m = 0 := by omega
    simp [hz] at h
  have hpow : m ^ 5 ≤ m ^ 6 := pow_le_pow_right₀ hm (by decide)
  have hcube : (m ^ 2) ^ 3 ≤ N ^ 3 := Nat.pow_le_pow_left hle 3
  rw [← pow_mul] at hcube
  exact (not_lt_of_ge (hpow.trans hcube)) h

end Ideal
