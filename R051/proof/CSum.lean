import Mathlib

namespace Ideal

theorem interp_sum {ι : Type*} (s : Finset ι) (w : ℝ → ι → ℝ) (c : ι → ℝ)
    (a b n u v V : ℝ) (han : a ≤ n) (hnb : n ≤ b)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (h : ∀ i ∈ s, (b-a)*n^2*w n i ≤ (b-n)*a^2*w a i + (n-a)*b^2*w b i)
    (ha : (∑ i ∈ s, c i * w a i) ≤ a*V*u)
    (hb : (∑ i ∈ s, c i * w b i) ≤ b*V*v) :
    (b-a)*n^2*(∑ i ∈ s, c i * w n i) ≤
      (b-n)*(a^3*V*u)+(n-a)*(b^3*V*v) := by
  calc
    _ ≤ (b-n)*a^2*(∑ i ∈ s, c i * w a i) +
        (n-a)*b^2*(∑ i ∈ s, c i * w b i) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro i hi
      rw [mul_left_comm _ (c i), mul_left_comm ((b-n)*a^2) (c i),
        mul_left_comm ((n-a)*b^2) (c i), ← mul_add]
      exact mul_le_mul_of_nonneg_left (h i hi) (hc i hi)
    _ ≤ (b-n)*a^2*(a*V*u) + (n-a)*b^2*(b*V*v) :=
      add_le_add (mul_le_mul_of_nonneg_left ha (mul_nonneg (sub_nonneg.mpr hnb) (sq_nonneg a)))
        (mul_le_mul_of_nonneg_left hb (mul_nonneg (sub_nonneg.mpr han) (sq_nonneg b)))
    _ = _ := by ring

end Ideal

