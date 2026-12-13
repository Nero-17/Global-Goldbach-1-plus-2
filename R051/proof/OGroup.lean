import OMain
import OModel

/- Ordinary estimates on an extended half-line. Adapted for Q248 from
   Change of Basis Project, revision 386c0473, Apache 2.0.
   The old cube cutoff, charge coefficients and numerical checks are retained. -/
namespace Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Blocks
open scoped BigOperators Classical

theorem groupBudget_of_paid {o : OrdinaryParams} {cash amount : ℕ}
    (ho : o.Valid) (range : o.hi < 2^200) (paid : Ideal.Paid o o.z o.y cash [])
    (quoted : ticks amount ≤ o.sharpMainLo-ticks cash) : OrdinaryRay o amount := by


  intro h N hA hB he hcub
  have hQ := (normalizer_pos (Z := o.z) (lt_of_lt_of_le
    (by have := ho.lo_min; omega : 0 < o.lo) hA)).le
  have main := Ideal.ordinary_S_sharp h ho range hA hB he
  have bill := paid.bound h N hA hB he hcub
  have sum_eq : D N o.z o.y/2 + E N o.z o.y o.hi/2 =
      ∑ q ∈ chargePrimes o.z o.y, halfCharge o N q := by
    rw [firstCharges_by_prime,squareCharges_by_prime,Finset.sum_div,Finset.sum_div,
      Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    unfold halfCharge
    split_ifs <;> simp
  rw [← sum_eq] at bill


  have num := (Rat.cast_le (K := ℝ)).mpr quoted
  have hprice : ((ticks amount : ℚ) : ℝ) = (amount : ℝ) / 1000000000000 := by
    norm_num [ticks, ordinaryTicks]
  rw [hprice, Rat.cast_sub] at num
  simp only [refundValue, List.map_nil, List.sum_nil, sub_zero] at bill
  have scale := mul_le_mul_of_nonneg_left num hQ
  rw [mul_sub] at scale
  linarith only [bill,main,scale]

end Ideal
