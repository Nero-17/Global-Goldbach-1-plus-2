import OnePlusTwoGRH.Weighted

namespace Ideal51
open OnePlusTwoGRH

theorem square_extra {Z Y B C u w m : ℕ}
    (hu : 0 < u ∧ (u - 1)^3 < B ∧ B ≤ u^3)
    (hw : 0 < w ∧ (w - 1)^3 < C ∧ C ≤ w^3) :
    squareCharge Z Y C m ≤ squareCharge Z Y B m +
      ((Finset.Ico (min Y u) (min Y w)).filter fun q => q^2 ∣ m).card := by
  unfold squareCharge
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro q hq
  obtain ⟨hqI, hprime, hcube, hdiv⟩ := Finset.mem_filter.mp hq
  apply Finset.mem_union.mpr
  by_cases hB : q^3 < B
  · exact Or.inl (Finset.mem_filter.mpr ⟨hqI, hprime, hB, hdiv⟩)
  have huq : u ≤ q := by
    by_contra h
    have hle : q ≤ u - 1 := by omega
    exact hB (lt_of_le_of_lt (Nat.pow_le_pow_left hle 3) hu.2.1)
  have hqw : q < w := by
    by_contra h
    exact (not_le_of_gt hcube) (hw.2.2.trans (Nat.pow_le_pow_left (le_of_not_gt h) 3))
  exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨(min_le_right Y u).trans huq, lt_min (Finset.mem_Ico.mp hqI).2 hqw⟩, hdiv⟩)

end Ideal51
