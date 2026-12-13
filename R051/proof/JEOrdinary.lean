import JCore
import ORay
import JEExcess
import JECombine

namespace Ideal51
open OnePlusTwoGRH

theorem ordinary (o l r : Release.RowBudget) (x y t u w N : ℕ)
    (h : Joined.test o l r x y t u w = true)
    (ho : Ideal.OrdinaryRay o.ordinary o.data.ordinaryNum)
    (grh : GRH) (hN : x ≤ N) (hNy : N ≤ y) (he : Even N) :
    normalizer N o.ordinary.z * (Joined.price o x u w : ℝ) ≤
      S N o.ordinary.z - D N o.ordinary.z o.ordinary.y / 2 -
        E N o.ordinary.z o.ordinary.y (y+1) / 2 := by
  simp only [Joined.test, Joined.ceilCube, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hu, hw⟩, hdata⟩, _⟩ := h
  obtain ⟨hx, _, hy, hoLo, hc, hz, hz', hY, _, _, _, _, _, _, _, hden, _⟩ := hdata
  have hcap := hNy.trans_lt hy
  have hcube := (Nat.pow_le_pow_left hNy 2).trans hc
  have hs := ho grh N (hoLo.trans hN) hcap he hcube
  have hb := excess_price (Z := o.ordinary.z) (Y := o.ordinary.y)
    hu hw (by omega : 0 < x) hN (by omega) hz' hY he hcap
  simp only [Joined.price, hden, Nat.cast_ofNat]
  exact combine_price (a := o.data.ordinaryNum) (j := min o.ordinary.y u)
    (k := min o.ordinary.y w) (x := x) hs hb

#print axioms ordinary
end Ideal51
