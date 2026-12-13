import JESum
import JEEach

namespace Ideal51
open OnePlusTwoGRH

theorem excess_price {N Z Y B C u w x : ℕ}
    (hu : 0 < u ∧ (u-1)^3 < B ∧ B ≤ u^3)
    (hw : 0 < w ∧ (w-1)^3 < C ∧ C ≤ w^3)
    (hx : 0 < x) (hxN : x ≤ N) (hz : 3 ≤ Z) (hz' : Z ≤ 59)
    (hY : Z ≤ Y) (he : Even N) (hcap : N < 4002000000000000000) :
    E N Z Y C ≤ E N Z Y B + ((min Y w - min Y u : ℕ) : ℝ) *
      (2 * (normalizer N Z * ((215 / 3) * (1 / ((min Y u : ℕ) : ℝ)^2 + 2 / (x : ℝ))))) := by
  refine (E_extra (N := N) (Z := Z) (Y := Y) hu hw).trans ?_
  refine add_le_add le_rfl ?_
  have hv : 0 < min Y u := lt_min (by omega) hu.1
  let c : ℝ := 2 * (normalizer N Z * ((215 / 3) * (1 / ((min Y u : ℕ) : ℝ)^2 + 2 / (x : ℝ))))
  calc
    _ ≤ ∑ _q ∈ Finset.Ico (min Y u) (min Y w), c :=
      Finset.sum_le_sum fun q hq =>
        each_price hx hxN hv (Finset.mem_Ico.mp hq).1 hz hz' he hcap
    _ = _ := by simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, c]

end Ideal51
