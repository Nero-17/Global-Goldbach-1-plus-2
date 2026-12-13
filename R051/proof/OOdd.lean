import Mathlib

namespace Ideal

open scoped BigOperators

private theorem odd_kernel_sum_r51 (t : ℝ) (k : ℕ) (ht : 0 < t) :
    12 * t^2 * (∑ j ∈ Finset.range k,
      (((2*j+1 : ℕ) : ℝ) / t) * (1 - (((2*j+1 : ℕ) : ℝ) / t))) =
    12 * (k : ℝ)^2 * t - 16 * (k : ℝ)^3 + 4 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    field_simp <;> ring

theorem odd_kernel_r51 (t : ℝ) (k : ℕ) (ht : 0 < t)
    (hk : ∀ j ∈ Finset.range k, ((2*j+1 : ℕ) : ℝ) < t) :
    (∑ j ∈ Finset.range k, (((2*j+1 : ℕ) : ℝ) / t) *
      (1 - (((2*j+1 : ℕ) : ℝ) / t))) ≤ (t+2)/12 := by
  by_cases h0 : k = 0
  · subst k
    simpa using (show (0 : ℝ) ≤ (t+2)/12 by positivity)
  by_cases h1 : k = 1
  · subst k
    have hone : 1 < t := by
      simpa using hk 0 (Finset.mem_range.mpr (by decide))
    rw [Finset.sum_range_one]
    have hsingle : (1 / t) * (1 - 1 / t) ≤ (t+2)/12 := by
      nlinarith only [hone, sq_nonneg (1 / t - 1 / 2)]
    simpa using hsingle
  have hlast := hk (k-1) (Finset.mem_range.mpr (by omega))
  have he : ((2*(k-1)+1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) := by
    exact_mod_cast (show 2*(k-1)+1+1 = 2*k by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
  have ht2 : 2 ≤ t := by linarith only [hlast, he, hk2]
  have hkbound : 2 * (k : ℝ) ≤ t^2 := by
    nlinarith only [hlast, he, ht2, sq_nonneg (t-2)]
  have hcub : 0 ≤ (t - 2 * (k : ℝ))^2 * (t + 4 * (k : ℝ)) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 12 * t^2 by positivity)
  rw [odd_kernel_sum_r51 t k ht]
  nlinarith only [hcub, hkbound]

end Ideal
