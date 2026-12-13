import Mathlib

namespace Ideal51

theorem combine_price {s d e e' v : ℝ} {a j k x : ℕ}
    (h : v * ((a : ℝ) / 1000000000000) ≤ s - d / 2 - e / 2)
    (hb : e' ≤ e + ((k - j : ℕ) : ℝ) *
      (2 * (v * ((215 / 3) * (1 / (j : ℝ) ^ 2 + 2 / (x : ℝ)))))) :
    v * ((((a : ℚ) / 1000000000000 - (215 / 3 : ℚ) * ((k - j : ℕ) : ℚ) *
      (1 / (j : ℚ) ^ 2 + 2 / (x : ℚ))) : ℚ) : ℝ) ≤ s - d / 2 - e' / 2 := by
  push_cast
  linear_combination h + hb / 2

end Ideal51
