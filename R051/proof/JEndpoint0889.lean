/- Q248 virtual endpoint adapted from OnePlusTwoGRH.Blocks.HighMacros.High06.Row0889.Switch at 386c0473. -/
import JPricePeak
import OnePlusTwoGRH.Blocks.HighMacros.High06.Parents
import OnePlusTwoGRH.Blocks.HighMacros.High06.Right
import OnePlusTwoGRH.Blocks.HighMacros.High06.Row0889.CheckedPages
import OnePlusTwoGRH.Blocks.HighMacros.High06.Row0889.ValidCross
import OnePlusTwoGRH.Blocks.HighMacros.High06.Row0889.ValidDiag

namespace OnePlusTwoGRH.Blocks.HighMacros.High06.Row0889

open Wide

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open OnePlusTwoGRH.Peak

private theorem joined_fallback : idle.Paid cell logPrice primes := Or.inl (by decide +kernel)

private theorem joined_fetchPaid (arr : Array ProductBand) (h : ∀ b ∈ arr.toList, b.Paid cell logPrice primes)
    (i : ℕ) : ((arr[i]?).getD idle).Paid cell logPrice primes := by
  cases eq : arr[i]? with
  | none => exact joined_fallback
  | some b => exact h b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? eq))

theorem joinedVirtualSwitching : GRH → Ideal51.Bound cell := by
  have wheel : sw.wheel.toFinset = OnePlusTwoGRH.Blocks.HighMacros.High06.axes := by decide +kernel
  apply Ideal51.v_switching_of_pages parents fine diagAt crossAt primes cash primes_nd primes_floor primes_complete
    support _ (by decide) (by decide)
    (by decide) log_bound (by decide +kernel) 189753924 (by decide)
    leftChain rightChain _ _ OnePlusTwoGRH.Blocks.HighMacros.High06.fine_bound _ _ _ _
  · rw [wheel]
    exact (by decide +kernel : OnePlusTwoGRH.Blocks.HighMacros.High06.axes ⊆ ordinaryAxes cell.Z)
  · intro p hp s hs
    obtain ⟨i,hi⟩ := an_index hp
    exact of_decide_eq_true (List.all_eq_true.mp (pagesOK (p,i) hi).2 s hs)
  · rw [wheel]
    exact OnePlusTwoGRH.Blocks.HighMacros.High06.parents_valid
  · exact joined_fetchPaid _ diagPaidList
  · exact joined_fetchPaid _ crossPaidList
  · exact fun z hz => (pagesOK z hz).1
  · rw [cashSum]
    exact budget

end OnePlusTwoGRH.Blocks.HighMacros.High06.Row0889

namespace Ideal51
open OnePlusTwoGRH

theorem endpoint0889 : GRH → Bound OnePlusTwoGRH.Blocks.HighMacros.High06.Row0889.cell :=
  OnePlusTwoGRH.Blocks.HighMacros.High06.Row0889.joinedVirtualSwitching

end Ideal51
