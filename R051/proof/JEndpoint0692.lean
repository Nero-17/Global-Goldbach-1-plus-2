/- Q248 virtual endpoint adapted from OnePlusTwoGRH.Peak.Replacement04.Row0692.Switch at 386c0473. -/
import JPricePeak
import OnePlusTwoGRH.Peak.Replacement04.Parents
import OnePlusTwoGRH.Peak.Replacement04.Right
import OnePlusTwoGRH.Peak.Replacement04.Row0692.CheckedPages
import OnePlusTwoGRH.Peak.Replacement04.Row0692.ValidCross
import OnePlusTwoGRH.Peak.Replacement04.Row0692.ValidDiag

namespace OnePlusTwoGRH.Peak.Replacement04.Row0692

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
  have wheel : sw.wheel.toFinset = OnePlusTwoGRH.Peak.Replacement04.axes := by decide +kernel
  apply Ideal51.v_switching_of_pages parents fine diagAt crossAt primes cash primes_nd primes_floor primes_complete
    support _ (by decide) (by decide)
    (by decide) log_bound (by decide +kernel) 52247149 (by decide)
    leftChain rightChain _ _ OnePlusTwoGRH.Peak.Replacement04.fine_bound _ _ _ _
  · rw [wheel]
    exact (by decide +kernel : OnePlusTwoGRH.Peak.Replacement04.axes ⊆ ordinaryAxes cell.Z)
  · intro p hp s hs
    obtain ⟨i,hi⟩ := an_index hp
    exact of_decide_eq_true (List.all_eq_true.mp (pagesOK (p,i) hi).2 s hs)
  · rw [wheel]
    exact OnePlusTwoGRH.Peak.Replacement04.parents_valid
  · exact joined_fetchPaid _ diagPaidList
  · exact joined_fetchPaid _ crossPaidList
  · exact fun z hz => (pagesOK z hz).1
  · rw [cashSum]
    exact budget

end OnePlusTwoGRH.Peak.Replacement04.Row0692

namespace Ideal51
open OnePlusTwoGRH

theorem endpoint0692 : GRH → Bound OnePlusTwoGRH.Peak.Replacement04.Row0692.cell :=
  OnePlusTwoGRH.Peak.Replacement04.Row0692.joinedVirtualSwitching

end Ideal51
