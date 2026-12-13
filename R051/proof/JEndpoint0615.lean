/- Q248 virtual endpoint adapted from OnePlusTwoGRH.Peak.Replacement01.Row0615.Switch at 386c0473. -/
import JPricePeak
import OnePlusTwoGRH.Peak.Replacement01.Parents
import OnePlusTwoGRH.Peak.Replacement01.Right
import OnePlusTwoGRH.Peak.Replacement01.Row0615.CheckedPages
import OnePlusTwoGRH.Peak.Replacement01.Row0615.ValidCross
import OnePlusTwoGRH.Peak.Replacement01.Row0615.ValidDiag

namespace OnePlusTwoGRH.Peak.Replacement01.Row0615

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
  have wheel : sw.wheel.toFinset = OnePlusTwoGRH.Peak.Replacement01.axes := by decide +kernel
  apply Ideal51.v_switching_of_pages parents fine diagAt crossAt primes cash primes_nd primes_floor primes_complete
    support _ (by decide) (by decide)
    (by decide) log_bound (by decide +kernel) 21758670 (by decide)
    leftChain rightChain _ _ OnePlusTwoGRH.Peak.Replacement01.fine_bound _ _ _ _
  · rw [wheel]
    exact (by decide +kernel : OnePlusTwoGRH.Peak.Replacement01.axes ⊆ ordinaryAxes cell.Z)
  · intro p hp s hs
    obtain ⟨i,hi⟩ := an_index hp
    exact of_decide_eq_true (List.all_eq_true.mp (pagesOK (p,i) hi).2 s hs)
  · rw [wheel]
    exact OnePlusTwoGRH.Peak.Replacement01.parents_valid
  · exact joined_fetchPaid _ diagPaidList
  · exact joined_fetchPaid _ crossPaidList
  · exact fun z hz => (pagesOK z hz).1
  · rw [cashSum]
    exact budget

end OnePlusTwoGRH.Peak.Replacement01.Row0615

namespace Ideal51
open OnePlusTwoGRH

theorem endpoint0615 : GRH → Bound OnePlusTwoGRH.Peak.Replacement01.Row0615.cell :=
  OnePlusTwoGRH.Peak.Replacement01.Row0615.joinedVirtualSwitching

end Ideal51
