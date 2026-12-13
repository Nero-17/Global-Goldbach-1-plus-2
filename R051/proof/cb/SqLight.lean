import SqRow
import SqRepresent

namespace Q248Pilot

open FiniteG3

structure WheelRowInput (b count headCost : ℕ) where
  bits : ℕ
  bitsExact : ∀ i : ℕ, bits.testBit i = true ↔ i < tableWidth ∧ (candidate b i).Prime
  countExact : (indices bits tableWidth).card = count
  head : BudgetOn bits tableWidth b 17 splitPrime headCost
  tail : BudgetOn bits tableWidth b splitPrime weightEnd 152877435

theorem WheelRowInput.strict {b count headCost n : ℕ} (row : WheelRowInput b count headCost)
    (hbMin : 17 ≤ b) (hbMax : b ≤ 181)
    (margin : headCost + 152877435 + threshold * 448 < threshold * count)
    (hn : rowStart tableWidth ≤ n) (hN : n ≤ 2677530181760)
    (hwheel : ((n % 30030 + 30030 - b) % 30030).Coprime 30030) :
    StrictWheelResult n := by
  have paid : BudgetOn row.bits tableWidth b 17 weightEnd (headCost + 152877435) :=
    row.head.join (by decide) (by decide) row.tail
  exact positiveRowStrict hbMin hbMax
    (fun i hi => ((row.bitsExact i).mp (mem_indices.mp hi).2).2)
    row.countExact paid margin hn hN hwheel

structure WheelInputs where
  row17 : WheelRowInput 17 1217569 611011993
  row19 : WheelRowInput 19 1216960 610689557
  row23 : WheelRowInput 23 1217272 610754572
  row181 : WheelRowInput 181 1216826 610592363
  row29 : WheelRowInput 29 1217392 611074899
  row37 : WheelRowInput 37 1217484 610905639
  row41 : WheelRowInput 41 1217022 610756338
  row43 : WheelRowInput 43 1218235 611436318
  row31 : WheelRowInput 31 1217006 610698194
  row47 : WheelRowInput 47 1218330 611393282
  row53 : WheelRowInput 53 1217551 611155984
  row67 : WheelRowInput 67 1217105 610887261

theorem strictRepresentationLight (rows : WheelInputs) {n : ℕ}
    (hn : 174173970153 ≤ n) (he : Even n) (hN : n ≤ 2677530181760) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q<r ∧ p+q*r=n) := by
  apply strict_to_representation
  change StrictWheelResult n
  have hrow : rowStart tableWidth ≤ n := hn
  obtain ⟨b, hb, hw⟩ := choose_base n he
  simp only [bases, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rows.row17.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row19.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row23.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row181.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row29.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row37.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row41.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row43.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row31.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row47.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row53.strict (by decide) (by decide) (by decide) hrow hN hw
  · exact rows.row67.strict (by decide) (by decide) (by decide) hrow hN hw

#print axioms strictRepresentationLight
end Q248Pilot
