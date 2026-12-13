import Mathlib

namespace Ideal

theorem interp_norm (a b n u v p g h V : ℝ)
    (ha : 0 < a) (han : a ≤ n) (hnb : n ≤ b) (hab : a < b) (hv : 0 ≤ V)
    (hi : (b-a)*n^2*h ≤ (b-n)*(a^3*V*u)+(n-a)*(b^3*V*v))
    (hc : (v*b^3-u*a^3)*n ≤ ((p-g)*(b-a))*n^3+a*b*(v*b^2-u*a^2)) :
    h ≤ n*V*(p-g) := by
  have hn : 0 < n := ha.trans_le han
  have hd : 0 < (b-a)*n^2 := mul_pos (sub_pos.mpr hab) (pow_pos hn 2)
  apply le_of_mul_le_mul_left _ hd
  refine hi.trans ?_
  calc
    _ = V * ((v*b^3-u*a^3)*n - a*b*(v*b^2-u*a^2)) := by ring
    _ ≤ V * (((p-g)*(b-a))*n^3) :=
      mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hc) hv
    _ = _ := by ring

end Ideal
