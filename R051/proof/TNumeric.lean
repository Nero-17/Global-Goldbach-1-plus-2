import WDefs

namespace Ideal

theorem transfer_numeric (N A S C W : ℝ) (hn : 0 < N) (ha : 0 ≤ A)
    (hs : 0 ≤ S) (ht : S ^ 5 * 16 ^ 5 ≤ 9 ^ 5 * N ^ 6)
    (hm : 8 ^ 5 * N ^ 6 ≤ 5 ^ 5 * A ^ 5)
    (hc : A - S ≤ N * C) (hw : 2 * (A - S) ≤ W) :
    83 * A ≤ 128 * N * C ∧ 83 * A ≤ 64 * W := by
  have hpow : (128 * S) ^ 5 ≤ (45 * A) ^ 5 := by
    rw [mul_pow, mul_pow]
    norm_num at ht hm ⊢
    linarith only [ht, hm]
  have hlin : 128 * S ≤ 45 * A := by
    by_contra! h
    exact (not_lt_of_ge hpow) (pow_lt_pow_left₀ h (by positivity) (by decide))
  constructor
  · linarith only [hlin, hc]
  · linarith only [hlin, hw]

theorem transfer_log (N A C W : ℝ) (hn : 0 < N)
    (ha : N ^ 2 / (25 * 10 ^ 10 * Real.log N ^ 2) ≤ A)
    (hc : 83 * A ≤ 128 * N * C) (hw : 83 * A ≤ 64 * W) :
    N / (4 * 10 ^ 11 * Real.log N ^ 2) ≤ C ∧
    N ^ 2 / (2 * 10 ^ 11 * Real.log N ^ 2) ≤ W := by
  have hnonneg : 0 ≤ N ^ 2 / (25 * 10 ^ 10 * Real.log N ^ 2) := by positivity
  have hcount : N * (N / (4 * 10 ^ 11 * Real.log N ^ 2)) =
      5 / 8 * (N ^ 2 / (25 * 10 ^ 10 * Real.log N ^ 2)) := by
    by_cases h : Real.log N = 0
    · simp [h]
    · field_simp
      <;> ring
  have hsum : N ^ 2 / (2 * 10 ^ 11 * Real.log N ^ 2) =
      5 / 4 * (N ^ 2 / (25 * 10 ^ 10 * Real.log N ^ 2)) := by
    by_cases h : Real.log N = 0
    · simp [h]
    · field_simp
      <;> ring
  constructor
  · apply le_of_mul_le_mul_left _ hn
    rw [hcount]
    linarith only [ha, hc, hnonneg]
  · rw [hsum]
    linarith only [ha, hw, hnonneg]

end Ideal

