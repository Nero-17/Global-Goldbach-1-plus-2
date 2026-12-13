import BGapCell

set_option autoImplicit false

namespace OnePlusTwoGRH.BGap

/-- The weighted certificate is retained on every half-open row. -/
def Interval (a b : ℕ) : Prop :=
  GRH → ∀ N : ℕ, a ≤ N → N < b → Even N →
    ∃ Z : ℕ, Z ≤ 59 ∧ normalizer N Z / 1000 ≤ G N Z

/-- Distinct left endpoints permit the overlap of the two upper lists. -/
theorem join {a b c d : ℕ} (left : Interval a b) (right : Interval c d)
    (overlap : c ≤ b) : Interval a d := by
  intro hGRH N hA hD hEven
  by_cases inLeft : N < b
  · exact left hGRH N hA inLeft hEven
  · exact right hGRH N (overlap.trans (le_of_not_gt inLeft)) hD hEven

end OnePlusTwoGRH.BGap
