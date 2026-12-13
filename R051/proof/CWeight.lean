import CConvex
import OnePlusTwoGRH.Wide.CellSwitch

namespace Ideal

open OnePlusTwoGRH Wide

theorem cb_weight_eq (s m : ℕ) : weight s (s-m) = cbWeight s m := by
  by_cases h : m < s
  · have hstep : (m : ℝ) + 1 ≤ (s : ℝ) := by
      exact_mod_cast (show m + 1 ≤ s from h)
    have hms : (m : ℝ) < (s : ℝ) := by exact_mod_cast h
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hs : (0 : ℝ) < (s : ℝ) := hm.trans_lt hms
    have hu : 0 < ((s : ℝ)-m)/s ∧ ((s : ℝ)-m)/s ≤ 1 :=
      ⟨div_pos (sub_pos.mpr hms) hs, (div_le_one hs).mpr (sub_le_self _ hm)⟩
    have hcomp : 1 - ((s : ℝ)-m)/s = (m : ℝ)/s := by
      calc
        _ = (s : ℝ)/s - ((s : ℝ)-m)/s := by rw [div_self hs.ne']
        _ = _ := by rw [← sub_div, sub_sub_cancel]
    simp only [weight, cbWeight, Nat.cast_sub h.le, if_pos hu, if_pos hstep,
      hcomp, mul_assoc]
  · have hsm : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_of_not_gt h)
    have hn : ¬ (m : ℝ) + 1 ≤ (s : ℝ) := by linarith
    simp [weight, cbWeight, Nat.sub_eq_zero_of_le (le_of_not_gt h), hn]

end Ideal
