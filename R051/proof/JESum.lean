import JECharge
import OnePlusTwoGRH.OrdinaryCharges

namespace Ideal51
open OnePlusTwoGRH
open scoped BigOperators

private theorem square_transpose (N Z : ℕ) (qs : Finset ℕ) :
    (∑ p ∈ candidates N Z, weight N p *
      (((qs.filter fun q => q ^ 2 ∣ N - p).card : ℕ) : ℝ)) =
      ∑ q ∈ qs, chargeWeight N Z (q ^ 2) := by
  simp only [chargeWeight, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

theorem E_extra {N Z Y B C u w : ℕ}
    (hu : 0 < u ∧ (u-1)^3 < B ∧ B ≤ u^3)
    (hw : 0 < w ∧ (w-1)^3 < C ∧ C ≤ w^3) :
    E N Z Y C ≤ E N Z Y B +
      ∑ q ∈ Finset.Ico (min Y u) (min Y w), chargeWeight N Z (q^2) := by
  unfold E
  rw [← square_transpose N Z (Finset.Ico (min Y u) (min Y w)), ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left
  · exact_mod_cast (square_extra (Z := Z) (Y := Y) (m := N - p) hu hw)
  · have hprime := (Finset.mem_filter.mp hp).2.1
    unfold weight
    dsimp only
    apply mul_nonneg
    · apply Real.log_nonneg
      exact_mod_cast hprime.one_le
    · split_ifs with h
      · exact mul_nonneg h.1.le (sub_nonneg.mpr h.2)
      · exact le_rfl

#print axioms E_extra
end Ideal51
