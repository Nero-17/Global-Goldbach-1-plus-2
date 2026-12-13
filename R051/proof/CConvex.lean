import Mathlib

namespace Ideal

noncomputable def cbWeight (s m : ℝ) : ℝ :=
  if m + 1 ≤ s then Real.log (s-m) * ((s-m)/s) * (m/s) else 0

private theorem cbWeight_scale (s m : ℝ) (hs : 0 < s) :
    s ^ 2 * cbWeight s m = m * (max (s-m) 1 * Real.log (max (s-m) 1)) := by
  unfold cbWeight
  split_ifs with h
  · rw [max_eq_left (by linarith : 1 ≤ s-m)]
    field_simp
    <;> ring
  · rw [max_eq_right (by linarith : s-m ≤ 1), Real.log_one]
    ring

private theorem clipped_log_jensen (x y u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u + v = 1) :
    max (u*x + v*y) 1 * Real.log (max (u*x + v*y) 1) ≤
    u * (max x 1 * Real.log (max x 1)) + v * (max y 1 * Real.log (max y 1)) := by
  have hx : 1 ≤ max x 1 := le_max_right _ _
  have hy : 1 ≤ max y 1 := le_max_right _ _
  have hle : max (u*x+v*y) 1 ≤ u * max x 1 + v * max y 1 := by
    refine max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hu)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hv)) ?_
    linarith only [h, mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]
  have hpos : 1 ≤ max (u*x+v*y) 1 := le_max_right _ _
  have h1 : 0 < max (u*x+v*y) 1 := by linarith only [hpos]
  have hc := Real.convexOn_mul_log.2
    (show max x 1 ∈ Set.Ici (0:ℝ) from le_trans zero_le_one hx)
    (show max y 1 ∈ Set.Ici (0:ℝ) from le_trans zero_le_one hy) hu hv h
  simp only [smul_eq_mul] at hc
  exact (mul_le_mul hle (Real.log_le_log h1 hle) (Real.log_nonneg hpos)
    (h1.le.trans hle)).trans hc

theorem cbWeight_interp (a b n m : ℝ) (ha : 0 < a) (han : a ≤ n)
    (hnb : n ≤ b) (hab : a < b) (hm : 0 ≤ m) :
    (b-a)*n^2*cbWeight n m ≤ (b-n)*a^2*cbWeight a m + (n-a)*b^2*cbWeight b m := by
  have hd := sub_pos.mpr hab
  have hu := div_nonneg (sub_nonneg.mpr hnb) hd.le
  have hv := div_nonneg (sub_nonneg.mpr han) hd.le
  have hs : (b-n)/(b-a) + (n-a)/(b-a) = 1 := by
    rw [← add_div, show b-n+(n-a)=b-a by ring, div_self hd.ne']
  have hlin : (b-n)/(b-a)*(a-m) + (n-a)/(b-a)*(b-m) = n-m := by
    field_simp
    <;> ring
  have h := clipped_log_jensen (a-m) (b-m) _ _ hu hv hs
  rw [hlin] at h
  have h' := mul_le_mul_of_nonneg_left h hm
  rw [mul_assoc (b-a), mul_assoc (b-n), mul_assoc (n-a),
    cbWeight_scale n m (ha.trans_le han), cbWeight_scale a m ha,
    cbWeight_scale b m (ha.trans hab)]
  rw [mul_comm (b-a)]
  exact (le_div_iff₀ hd).mp
    (show m * (max (n-m) 1 * Real.log (max (n-m) 1)) ≤
      ((b-n) * (m * (max (a-m) 1 * Real.log (max (a-m) 1))) +
       (n-a) * (m * (max (b-m) 1 * Real.log (max (b-m) 1)))) / (b-a) from
      h'.trans_eq (by ring))

end Ideal

