import Mathlib

namespace Ideal

theorem cubic_tangent (c d e x y t : ℝ) (hc : 0 < c) (hx : 0 ≤ x)
    (hxt : x ≤ t) (hty : t ≤ y)
    (h : d*x ≤ c*y^2*(3*x-2*y)+e ∧ d*y ≤ c*y^3+e) :
    d*t ≤ c*t^3+e := by
  have ht : 0 ≤ t := hx.trans hxt
  have hy : 0 ≤ y := ht.trans hty
  have hrem : 0 ≤ c * (t-y)^2 * (t+2*y) := by positivity
  rcases le_total d (3*c*y^2) with hd | hd
  · have hstep := mul_nonneg (sub_nonneg.mpr hxt) (sub_nonneg.mpr hd)
    linear_combination h.1 + hstep + hrem
  · have hstep := mul_nonneg (sub_nonneg.mpr hty) (sub_nonneg.mpr hd)
    linear_combination h.2 + hstep + hrem

end Ideal
