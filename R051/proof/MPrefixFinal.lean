import WMain
import TTriangle
import MPrefixNum

namespace Ideal
open scoped Classical

private theorem prefix_big {N m : ℕ} (hN : 4 ≤ N) (he : Even N)
    (hp : (N-m).Prime) (hg : good m) (hw : N ≤ 2*m) : big N m := by
  by_cases h4 : N = 4
  · subst N
    have hm : m = 2 := by have := hp.two_le; omega
    subst m
    exact ⟨2, Nat.prime_two, dvd_refl _, by decide⟩
  · have h6 : 6 ≤ N := by obtain ⟨k, hk⟩ := he; omega
    have hn : 32 < N^2 := lt_of_lt_of_le (by decide : 32 < (6 : ℕ)^2)
      (Nat.pow_le_pow_left h6 2)
    have h1 : 0 < N := by omega
    have h2 := Nat.mul_lt_mul_of_pos_right hn (pow_pos h1 3)
    have h3 := Nat.pow_le_pow_left hw 5
    rw [mul_pow] at h3
    apply big_of_good hg
    by_contra! hle
    have h4' := Nat.mul_le_mul_left 32 hle
    linarith only [h2, h3, h4']

private theorem prefix_sum {N m : ℕ} (hm : m ∈ Finset.Icc 2 N)
    (hp : (N-m).Prime) (hg : good m) (hb : big N m) (hw : N ≤ 2*m) :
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
        have hlo : (-1 : ℝ) ≤ (weight N j : ℝ) := by exact_mod_cast weight_lower N j
        linarith only [mul_le_mul_of_nonneg_left hlo hj]
      · rw [if_neg hs, add_zero]
        exact mul_nonneg hj (by exact_mod_cast weight_no_loss (lt_of_not_ge hs))
    · rw [if_neg hpr, zero_add]
      split <;> positivity
  have hsum := Finset.single_le_sum hnon hm
  rw [Finset.sum_add_distrib] at hsum
  have hf : (N : ℝ) ≤ f m := by
    unfold f
    rw [if_pos hp]
    have htw : (2 : ℝ) ≤ (weight N m : ℝ) := by exact_mod_cast weight_good_big hg hb
    have hN : (N : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hw
    exact hN.trans ((mul_comm (2 : ℝ) (m : ℝ)).le.trans
      (mul_le_mul_of_nonneg_left htw (Nat.cast_nonneg _)))
  have hg0 : 0 ≤ g m := by unfold g; split <;> positivity
  have ht : (∑ j ∈ Finset.Icc 2 N, g j) * 16 ≤ 9 * (N : ℝ) := triangle2 N
  change (N : ℝ)/4 ≤ ∑ j ∈ Finset.Icc 2 N, f j
  linarith only [hf, hg0, ht, hsum, Nat.cast_nonneg (α := ℝ) N]

theorem prefix_transfer {N : ℕ} (hN : 4 ≤ N) (he : Even N) (hu : N < 2628072000000)
    (hw : ∃ m ∈ Finset.Icc 2 N, (N-m).Prime ∧ good m ∧ N ≤ 2*m) :
    (N : ℝ) / (4*10^11 * Real.log N ^ 2) ≤
      (((Finset.Icc 2 N).filter fun m => (N-m).Prime ∧ good m ∧ big N m).card : ℝ) ∧
    (N : ℝ)^2 / (2*10^11 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime then (m : ℝ) * (weight N m : ℝ) else 0) := by
  obtain ⟨m, hm, hp, hg, hsize⟩ := hw
  have hb := prefix_big hN he hp hg hsize
  obtain ⟨ha, hs⟩ := prefix_num hN hu
  refine ⟨ha.trans ?_, hs.trans (prefix_sum hm hp hg hb hsize)⟩
  have hcard : 1 ≤ ((Finset.Icc 2 N).filter fun j => (N-j).Prime ∧ good j ∧ big N j).card :=
    Finset.card_pos.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, hp, hg, hb⟩⟩
  exact_mod_cast hcard

end Ideal
