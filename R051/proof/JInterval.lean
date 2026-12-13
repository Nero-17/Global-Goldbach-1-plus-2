import JEOrdinary
import JSwitch
import BGapInterval

namespace Ideal51
open OnePlusTwoGRH

theorem interval (o l r : Release.RowBudget) (x y t u w : ℕ)
    (h : Joined.test o l r x y t u w = true)
    (ho : Ideal.OrdinaryRay o.ordinary o.data.ordinaryNum)
    (hl : GRH → Bound l.data) (hr : GRH → Bound r.data) :
    BGap.Interval x (y + 1) := by
  intro grh N hN htop he
  have hNy : N ≤ y := Nat.le_of_lt_succ htop
  have hOrd := Ideal51.ordinary o l r x y t u w N h ho grh hN hNy he
  have hSw := Ideal51.switch o l r x y t u w N h (hl grh) (hr grh) hN hNy
  have checks := h
  simp only [Joined.test, Bool.and_eq_true, decide_eq_true_eq] at checks
  obtain ⟨_, _, _, _, _, h19, hz, hzy, hcube, _⟩ := checks.1.2
  have hz2 : 2 ≤ o.ordinary.z := le_trans (by decide : 2 ≤ 19) h19
  have hsize : y + 1 ≤ o.ordinary.z * o.ordinary.y ^ 3 := Nat.succ_le_of_lt hcube
  refine ⟨o.ordinary.z, hz, ?_⟩
  calc
    normalizer N o.ordinary.z / 1000 =
        normalizer N o.ordinary.z * (Joined.price o x u w : ℝ) -
        normalizer N o.ordinary.z * ((Joined.price o x u w : ℝ) - 1/1000) := by ring
    _ ≤ G N o.ordinary.z :=
      (sub_le_sub hOrd hSw).trans
        (weighted_balance pointwise_bound hz2 hzy hsize htop)

end Ideal51
