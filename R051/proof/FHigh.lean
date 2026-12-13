import FPower

namespace Ideal

theorem mass_power_bound (x A : ℝ) (hx : 4 * 10 ^ 18 ≤ x)
    (hA : x ^ 2 / (25 * 10 ^ 10 * (Real.log x) ^ 2) ≤ A) :
    8 ^ 5 * x ^ 6 ≤ 5 ^ 5 * A ^ 5 := by
  have hx1 : 1 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hp := log_power_bound x hx
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hA 5) (by norm_num : (0 : ℝ) ≤ 5 ^ 5))
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (5 ^ 5 * x ^ 6) * ((4 * 10 ^ 11 : ℝ) ^ 5 * (Real.log x) ^ 10) := by ring
    _ ≤ (5 ^ 5 * x ^ 6) * x ^ 4 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

theorem mass_of_volume (x A X V : ℝ) (hx : 0 < x) (hl : 0 < Real.log x)
    (hX : x / 6 ≤ X) (hV : 6 / (25 * Real.log x) ≤ V)
    (hcell : 1 / 10000000000 * (X * V) ≤ Real.log x / x * A) :
    x ^ 2 / (25 * 10 ^ 10 * (Real.log x) ^ 2) ≤ A := by
  apply le_of_mul_le_mul_left _ (div_pos hl hx)
  calc
    _ = 1 / 10000000000 * (x / 6 * (6 / (25 * Real.log x))) := by
      field_simp
      <;> ring
    _ ≤ 1 / 10000000000 * (X * V) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hX hV (by positivity) ((by positivity : 0 ≤ x / 6).trans hX)
    _ ≤ _ := hcell

end Ideal

