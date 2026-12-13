import Mathlib

namespace Ideal

theorem log_four_e18_le : Real.log (4 * 10 ^ 18 : ℝ) ≤ 43 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  calc
    (4 * 10 ^ 18 : ℝ) ≤ ((2718 : ℝ) / 1000) ^ 43 := by norm_num
    _ ≤ Real.exp 1 ^ 43 := pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.exp_one_gt_d9]) _
    _ = Real.exp 43 := by rw [← Real.exp_nat_mul]; norm_num

theorem log_four_e18_ge : (24 : ℝ) ≤ Real.log (4 * 10 ^ 18 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  calc
    Real.exp 24 = Real.exp 1 ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (3 : ℝ) ^ 24 := pow_le_pow_left₀ (Real.exp_pos _).le
      (by linarith only [Real.exp_one_lt_d9]) _
    _ ≤ 4 * 10 ^ 18 := by norm_num

end Ideal
