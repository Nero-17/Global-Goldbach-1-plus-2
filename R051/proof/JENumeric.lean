import Mathlib

namespace Ideal51

theorem fee_numeric {N q v x V : ℝ} (hx : 0 < x) (hxN : x ≤ N)
    (hv : 0 < v) (hvq : v ≤ q) (hV : 3/20 ≤ V) (hlog : Real.log N ≤ 43) :
    Real.log N / 12 * (N / q^2 + 2) / 2 ≤
      N / 6 * V * ((215/3) * (1/v^2 + 2/x)) := by
  have hN : 0 < N := hx.trans_le hxN
  have hq : 0 < q := hv.trans_le hvq
  have hfirst : N / q^2 ≤ N / v^2 :=
    div_le_div_of_nonneg_left hN.le (by positivity) (by gcongr)
  have hsecond : (2 : ℝ) ≤ N * (2/x) := by
    rw [← mul_div_assoc, le_div_iff₀ hx]
    linarith only [hxN]
  calc
    Real.log N / 12 * (N / q^2 + 2) / 2
        ≤ 43 / 12 * (N / q^2 + 2) / 2 := by gcongr
    _ ≤ 43 / 12 * (N / v^2 + N * (2/x)) / 2 := by gcongr
    _ = N / 6 * (3/20) * ((215/3) * (1/v^2 + 2/x)) := by ring
    _ ≤ N / 6 * V * ((215/3) * (1/v^2 + 2/x)) := by gcongr

end Ideal51
