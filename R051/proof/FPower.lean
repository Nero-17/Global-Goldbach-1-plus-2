import FLog

namespace Ideal

theorem log_power_bound (x : ℝ) (hx : 4 * 10 ^ 18 ≤ x) :
    (4 * 10 ^ 11 : ℝ) ^ 5 * (Real.log x)^10 ≤ x ^ 4 := by
  have hbase : (0 : ℝ) < 4 * 10 ^ 18 := by norm_num
  have hpos : 0 < x := lt_of_lt_of_le hbase hx
  have hlog := Real.log_le_log hbase hx
  have hnonneg : 0 ≤ Real.log x := by linarith [log_four_e18_ge]
  let y := Real.log x - Real.log (4 * 10 ^ 18 : ℝ)
  have hy : 0 ≤ y := sub_nonneg.mpr hlog
  have hlinear : Real.log x ≤ 43 * Real.exp (y / 43) := by
    have ht := Real.add_one_le_exp (y / 43)
    have hxy : Real.log x ≤ y + 43 := by
      dsimp [y]
      linarith [log_four_e18_le]
    linarith
  have hexp : Real.exp (y / 43) ^ 10 ≤ Real.exp y ^ 4 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    norm_num
    <;> linarith
  have hscale : (4 * 10 ^ 18 : ℝ) * Real.exp y = x := by
    dsimp [y]
    rw [Real.exp_sub, Real.exp_log hpos, Real.exp_log hbase]
    field_simp
  have hend : (4 * 10 ^ 11 : ℝ) ^ 5 * 43 ^ 10 ≤ (4 * 10 ^ 18 : ℝ) ^ 4 := by
    norm_num
  calc
    (4 * 10 ^ 11 : ℝ) ^ 5 * (Real.log x)^10
        ≤ (4 * 10 ^ 11 : ℝ) ^ 5 * (43 * Real.exp (y / 43)) ^ 10 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hlinear 10) (by positivity)
    _ = ((4 * 10 ^ 11 : ℝ) ^ 5 * 43 ^ 10) * Real.exp (y / 43) ^ 10 := by
      rw [mul_pow (43 : ℝ), mul_assoc]
    _ ≤ (4 * 10 ^ 18 : ℝ) ^ 4 * Real.exp y ^ 4 :=
      mul_le_mul hend hexp (by positivity) (by positivity)
    _ = x ^ 4 := by rw [← mul_pow, hscale]

end Ideal
