import WDefs

namespace Ideal
open scoped Classical

theorem mid_numeric (N A : ℝ) (hn : 2628072000000 ≤ N)
    (ha : N ^ 2 / 2580000 ≤ A) :
    N ^ 2 / (25 * 10^10 * Real.log N ^ 2) ≤ A ∧
    8^5 * N^6 ≤ 5^5 * A^5 := by
  have hp : 0 < N := by linarith only [hn]
  constructor
  · have hlog : (1:ℝ)/2 ≤ Real.log N := by
      have h := Real.log_le_log (show (0:ℝ) < 2 by norm_num)
        (show (2:ℝ) ≤ N by linarith only [hn])
      linarith only [h, Real.log_two_gt_d9]
    have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hlog 2
    exact le_trans (div_le_div_of_nonneg_left (sq_nonneg N)
      (by norm_num : (0:ℝ) < 2580000) (by linarith only [hs])) ha
  · have hsmall : 8^5 * (2580000:ℝ)^5 ≤ 5^5 * N^4 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2628072000000) hn 4
      linarith only [h]
    calc
      8^5 * N^6 = (8^5 * (2580000:ℝ)^5) * (N^6 / 2580000^5) := by ring
      _ ≤ (5^5 * N^4) * (N^6 / 2580000^5) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = 5^5 * (N^2 / 2580000)^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 5)
        (by norm_num)

theorem mid_transfer_inputs {N : ℕ} (hn : 2628072000000 ≤ N)
    (h : (N : ℝ)^2 / 2580000 ≤
      ∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0) :
    (N : ℝ)^2 / (25 * 10^10 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0) ∧
    8^5 * (N : ℝ)^6 ≤ 5^5 *
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0)^5 :=
  mid_numeric N _ (by exact_mod_cast hn) h

end Ideal
