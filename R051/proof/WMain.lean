import WDefs
import WCard
import WExtract
import WGood
import WScore
import WBig

namespace Ideal

private theorem split_factors (N m : ℕ) :
    (smallFactors N m).card + (largeFactors N m).card = m.primeFactors.card := by
  unfold smallFactors largeFactors
  have heq : m.primeFactors.filter (fun q => N ^ 3 < q ^ 10) =
      m.primeFactors.filter (fun q => ¬ q ^ 10 ≤ N ^ 3) := by
    ext q
    simp only [Finset.mem_filter, not_le]
  rw [heq]
  exact
    (Finset.card_filter_add_card_filter_not
      (fun q : ℕ => q ^ 10 ≤ N ^ 3))

private theorem score_pos_aux {N m d t : ℕ} (ht : t ≤ 3)
    (hw : 0 < score N m d t) : d ≤ 1 ∧ d + t ≤ 2 := by
  unfold score at hw
  split_ifs at hw <;> omega

theorem weight_pos {N m : ℕ} (hm : 2 ≤ m) (hN : m ≤ N)
    (hw : 0 < weight N m) : good m := by
  obtain ⟨hd, hdt⟩ := score_pos_aux (N := N) (m := m) (d := charge N m)
    (large_card hm hN) hw
  unfold charge at hd hdt
  have hsplit := split_factors N m
  exact good_extract hm (by omega) (by omega)

private theorem score_good_aux {N m d t : ℕ} (h : d + t ≤ 2) :
    0 ≤ score N m d t ∧ (0 < t → 2 ≤ score N m d t) := by
  unfold score
  split_ifs <;> omega

private theorem good_charge {N m : ℕ} (hg : good m) :
    charge N m + (largeFactors N m).card ≤ 2 := by
  obtain ⟨_, hr, hc⟩ := good_data hg
  have hs := split_factors N m
  unfold charge
  omega

theorem weight_good {N m : ℕ} (hg : good m) : 0 ≤ weight N m :=
  (score_good_aux (N := N) (m := m) (good_charge (N := N) hg)).1

theorem weight_good_big {N m : ℕ} (hg : good m) (hb : big N m) :
    2 ≤ weight N m := by
  apply (score_good_aux (N := N) (m := m) (good_charge (N := N) hg)).2
  obtain ⟨q, hp, hd, ht⟩ := hb
  have hm := (good_data hg).1
  exact Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, ht⟩⟩

theorem weight_good_large {N m : ℕ} (hg : good m) (h : N ^ 3 < m ^ 5) :
    2 ≤ weight N m :=
  weight_good_big hg (big_of_good hg h)

end Ideal



