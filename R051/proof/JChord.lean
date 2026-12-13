import CConvex
import CSum
import CTangent
import CNorm

namespace Ideal51
open Ideal

private theorem chord_cost (a b n L R C x y t : ℝ)
    (hC : 0 ≤ C) (hx : 0 ≤ x) (hxn : x ≤ n) (hny : n ≤ y) (ht : 0 ≤ t)
    (hl : (b-x)*L*a^2+(x-a)*R*b^2 ≤ C*t^2*(3*x-2*t))
    (hr : (b-y)*L*a^2+(y-a)*R*b^2 ≤ C*t^2*(3*y-2*t)) :
    (b-n)*L*a^2+(n-a)*R*b^2 ≤ C*n^3 := by
  have hn : 0 ≤ n := hx.trans hxn
  have hrem : 0 ≤ C * (n-t)^2 * (n+2*t) := by positivity
  rcases le_total (R*b^2-L*a^2) (3*C*t^2) with hd | hd
  · have hstep := mul_nonneg (sub_nonneg.mpr hxn) (sub_nonneg.mpr hd)
    linear_combination hl + hstep + hrem
  · have hstep := mul_nonneg (sub_nonneg.mpr hny) (sub_nonneg.mpr hd)
    linear_combination hr + hstep + hrem

theorem chord {ι : Type*} (s : Finset ι) (m c : ι → ℝ)
    (a b n L R p V x y t : ℝ)
    (ha : 0 < a) (han : a ≤ n) (hnb : n ≤ b) (hab : a < b)
    (hv : 0 ≤ V) (hpg : 1/1000 < p)
    (hx : 0 ≤ x) (hxn : x ≤ n) (hny : n ≤ y) (ht : 0 ≤ t)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hleft : (∑ i ∈ s, c i * cbWeight a (m i)) ≤ V*L)
    (hright : (∑ i ∈ s, c i * cbWeight b (m i)) ≤ V*R)
    (hleft_test : (b-x)*L*a^2+(x-a)*R*b^2 ≤ (p-1/1000)*(b-a)*t^2*(3*x-2*t))
    (hright_test : (b-y)*L*a^2+(y-a)*R*b^2 ≤ (p-1/1000)*(b-a)*t^2*(3*y-2*t)) :
    (∑ i ∈ s, c i * cbWeight n (m i)) ≤ n*V*(p-1/1000) := by
  have hn : 0 < n := ha.trans_le han
  have hd : 0 < (b-a)*n^2 := mul_pos (sub_pos.mpr hab) (pow_pos hn 2)
  have hcost := chord_cost a b n L R ((p-1/1000)*(b-a)) x y t
    (mul_nonneg (sub_nonneg.mpr hpg.le) (sub_nonneg.mpr hab.le)) hx hxn hny ht
    hleft_test hright_test
  apply le_of_mul_le_mul_left _ hd
  calc
    _ ≤ (b-n)*a^2*(∑ i ∈ s, c i * cbWeight a (m i)) +
        (n-a)*b^2*(∑ i ∈ s, c i * cbWeight b (m i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro i hi
      rw [mul_left_comm _ (c i), mul_left_comm ((b-n)*a^2) (c i),
        mul_left_comm ((n-a)*b^2) (c i), ← mul_add]
      exact mul_le_mul_of_nonneg_left (cbWeight_interp a b n (m i) ha han hnb hab (hm i hi))
        (hc i hi)
    _ ≤ (b-n)*a^2*(V*L) + (n-a)*b^2*(V*R) :=
      add_le_add (mul_le_mul_of_nonneg_left hleft (mul_nonneg (sub_nonneg.mpr hnb) (sq_nonneg a)))
        (mul_le_mul_of_nonneg_left hright (mul_nonneg (sub_nonneg.mpr han) (sq_nonneg b)))
    _ = V * ((b-n)*L*a^2+(n-a)*R*b^2) := by ring
    _ ≤ V * ((p-1/1000)*(b-a)*n^3) := mul_le_mul_of_nonneg_left hcost hv
    _ = _ := by ring

end Ideal51
