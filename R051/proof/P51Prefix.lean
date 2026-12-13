import P51Row
import MPrefixFinal
import ProductPrefix180456514560

namespace Ideal
open scoped Classical

private theorem prefix51_big {N m : ℕ} (hlo : 180456514560 < N)
    (hg : good m) (hw : N ≤ 30 * m) : big N m := by
  have hlarge : (30 : ℕ)^5 < N^2 :=
    lt_of_lt_of_le (by decide : (30 : ℕ)^5 < 5000^2)
      (Nat.pow_le_pow_left (by omega) 2)
  have hpos : 0 < N := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_right hlarge (pow_pos hpos 3)
  have h₂ := Nat.pow_le_pow_left hw 5
  rw [mul_pow] at h₂
  apply big_of_good hg
  by_contra! hle
  have h₃ := Nat.mul_le_mul_left (30^5) hle
  linarith only [h₁, h₂, h₃]

/-- A lower bound from any fifteen retained complements. -/
private theorem prefix51_sum {N : ℕ} (hlo : 180456514560 < N)
    (many : 15 ≤ (prefix51_candidates N).card) :
    (N : ℝ)/4 ≤ ∑ j ∈ Finset.Icc 2 N,
      if (N-j).Prime then (j : ℝ) * (weight N j : ℝ) else 0 := by
  let f := fun j : ℕ => if (N-j).Prime then (j : ℝ) * (weight N j : ℝ) else 0
  let g := fun j : ℕ => if j^2 ≤ N then (j : ℝ) else 0
  have hnon : ∀ j ∈ Finset.Icc 2 N, 0 ≤ f j + g j := by
    intro j _
    unfold f g
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    by_cases hpr : (N-j).Prime
    · rw [if_pos hpr]
      by_cases hs : j^2 ≤ N
      · rw [if_pos hs]
        have hwlo : (-1 : ℝ) ≤ (weight N j : ℝ) := by exact_mod_cast weight_lower N j
        linarith only [mul_le_mul_of_nonneg_left hwlo hj]
      · rw [if_neg hs, add_zero]
        exact mul_nonneg hj (by exact_mod_cast weight_no_loss (lt_of_not_ge hs))
    · rw [if_neg hpr, zero_add]
      split <;> positivity
  have hsub : prefix51_candidates N ⊆ Finset.Icc 2 N := by
    intro j hj
    exact (mem_prefix51_candidates.mp hj).1
  have pay (j : ℕ) (hj : j ∈ prefix51_candidates N) :
      (N : ℝ) / 15 ≤ f j + g j := by
    obtain ⟨_, hp, hg, hw⟩ := mem_prefix51_candidates.mp hj
    have htw : (2 : ℝ) ≤ (weight N j : ℝ) := by
      exact_mod_cast weight_good_big hg (prefix51_big hlo hg hw)
    have hsize : (N : ℝ) ≤ 30 * (j : ℝ) := by exact_mod_cast hw
    have hg0 : 0 ≤ g j := by unfold g; split <;> positivity
    unfold f
    rw [if_pos hp]
    linarith only [hsize, hg0, mul_le_mul_of_nonneg_left htw (Nat.cast_nonneg j)]
  have hcard : (15 : ℝ) ≤ ((prefix51_candidates N).card : ℝ) := by
    exact_mod_cast many
  have hsum : (N : ℝ) ≤ ∑ j ∈ Finset.Icc 2 N, (f j + g j) := by
    calc
      (N : ℝ) = 15 * ((N : ℝ) / 15) := by ring
      _ ≤ ((prefix51_candidates N).card : ℝ) * ((N : ℝ) / 15) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ∑ _j ∈ prefix51_candidates N, ((N : ℝ) / 15) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ prefix51_candidates N, (f j + g j) := Finset.sum_le_sum pay
      _ ≤ ∑ j ∈ Finset.Icc 2 N, (f j + g j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnon j hj)
  rw [Finset.sum_add_distrib] at hsum
  have ht : (∑ j ∈ Finset.Icc 2 N, g j) * 16 ≤ 9 * (N : ℝ) := triangle2 N
  change (N : ℝ)/4 ≤ ∑ j ∈ Finset.Icc 2 N, f j
  linarith only [ht, hsum, Nat.cast_nonneg (α := ℝ) N]

theorem prefix51_transfer {N : ℕ} (hN : 4 ≤ N) (he : Even N) (hu : N < 2628072000000)
    :
    (N : ℝ) / (4*10^11 * Real.log N ^ 2) ≤
      (((Finset.Icc 2 N).filter fun m => (N-m).Prime ∧ good m ∧ big N m).card : ℝ) ∧
    (N : ℝ)^2 / (2*10^11 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime then (m : ℝ) * (weight N m : ℝ) else 0) := by
  by_cases small : N ≤ 180456514560
  · apply prefix_transfer hN he hu
    obtain ⟨p, q, hp, hq, h⟩ :=
      SmallGoldbach.ProductPrefix180456514560.binaryGoldbachUpTo N he hN small
    rcases le_total p q with hle | hle
    · refine ⟨q, Finset.mem_Icc.mpr ⟨hq.two_le, by omega⟩, ?_, Or.inl hq, by omega⟩
      rw [show N - q = p by omega]
      exact hp
    · refine ⟨p, Finset.mem_Icc.mpr ⟨hp.two_le, by omega⟩, ?_, Or.inl hp, by omega⟩
      rw [show N - p = q by omega]
      exact hq
  have hl := Nat.lt_of_not_ge small
  have many := prefix51_wheel_card Q248Pilot.originalWheelRows hl he (by omega)
  have fifteen : 15 ≤ (prefix51_candidates N).card :=
    le_trans (by decide : 15 ≤ (460 : ℕ)) many
  obtain ⟨ha, hs⟩ := prefix_num hN hu
  refine ⟨ha.trans ?_, hs.trans (prefix51_sum hl fifteen)⟩
  have subset : prefix51_candidates N ⊆
      (Finset.Icc 2 N).filter (fun m => (N-m).Prime ∧ good m ∧ big N m) := by
    intro m hm
    obtain ⟨hI, hp, hg, hw⟩ := mem_prefix51_candidates.mp hm
    exact Finset.mem_filter.mpr ⟨hI, hp, hg, prefix51_big hl hg hw⟩
  have lower := (show 1 ≤ (prefix51_candidates N).card from
    le_trans (by decide : 1 ≤ (15 : ℕ)) fifteen).trans (Finset.card_le_card subset)
  exact_mod_cast lower

#print axioms prefix51_transfer

end Ideal
