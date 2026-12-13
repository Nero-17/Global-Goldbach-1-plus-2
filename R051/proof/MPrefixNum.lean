import WDefs

namespace Ideal

theorem prefix_num {N : ℕ} (hN : 4 ≤ N) (hu : N < 2628072000000) :
    (N : ℝ) / (4 * 10^11 * Real.log N ^ 2) ≤ 1 ∧
    (N : ℝ)^2 / (2 * 10^11 * Real.log N ^ 2) ≤ (N : ℝ) / 4 := by
  have h4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : (0 : ℝ) < N := by linarith
  have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hl : (1 : ℝ) / 2 ≤ Real.log N :=
    h2.trans (Real.log_le_log (by norm_num) (by linarith only [h4]))
  have hp : 0 < Real.log N := by linarith
  have hbound : (N : ℝ) ≤ 50000000000 * Real.log N ^ 2 := by
    by_cases h : 65536 ≤ N
    · have hu' : (N : ℝ) < 2628072000000 := by exact_mod_cast hu
      have h16 : (2 : ℝ) ^ 16 ≤ N := by
        norm_num
        exact_mod_cast h
      have hlog := Real.log_le_log (by positivity) h16
      rw [Real.log_pow] at hlog
      norm_num at hlog
      have h8 : (8 : ℝ) ≤ Real.log N := by linarith only [hlog, h2]
      nlinarith only [hu', sq_nonneg (Real.log N - 8), h8]
    · have hs : (N : ℝ) < 65536 := by exact_mod_cast (lt_of_not_ge h)
      nlinarith only [hs, sq_nonneg (Real.log N - 1/2), hl]
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hbound, sq_nonneg (Real.log N)]
  · apply (div_le_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hbound hx.le]

end Ideal
