import VCore
import CWeight
import CConvex

namespace Ideal

open OnePlusTwoGRH Wide

theorem virtualT_halves (N S Z Y : ℕ) :
    virtualT N S Z Y / 2 =
      ∑ p ∈ candidates N Z,
        (((switchCharge Y (N-p) : ℝ) / 2) * cbWeight S ((N-p : ℕ) : ℝ)) := by
  rw [virtualT, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [cb_weight_eq S (N-p)]
  ring

theorem switch_half_nonneg (Y m : ℕ) :
    (0 : ℝ) ≤ (switchCharge Y m : ℝ) / 2 :=
  div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem volume_sixth_nonneg (N Z : ℕ) :
    (0 : ℝ) ≤ volume N Z / 6 := by
  refine div_nonneg ?_ (by norm_num)
  unfold volume
  apply Finset.prod_nonneg
  intro q hq
  have hq3 : (3 : ℝ) ≤ q := by
    exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hq).1).1
  exact div_nonneg (by linarith) (by linarith)

end Ideal
