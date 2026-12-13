import WDefs

namespace Ideal
open scoped Classical

theorem weight_bound (N : ℕ)
    (hgood : ∀ m ∈ Finset.Icc 2 N, good m → 0 ≤ weight N m)
    (hstrong : ∀ m ∈ Finset.Icc 2 N, good m → N ^ 3 < m ^ 5 → 2 ≤ weight N m)
    (hsmall : ∀ m ∈ Finset.Icc 2 N, -1 ≤ weight N m)
    (hlarge : ∀ m ∈ Finset.Icc 2 N, N ^ 3 < m ^ 5 → 0 ≤ weight N m) :
    2 * ((∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0) -
      (∑ m ∈ Finset.Icc 2 N, if m ^ 5 ≤ N ^ 3 then (m : ℝ) else 0)) ≤
    (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime then (m : ℝ) * (weight N m : ℝ) else 0) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m hm
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  by_cases hp : (N-m).Prime
  · rw [if_pos hp]
    by_cases hg : good m
    · rw [if_pos (And.intro hp hg)]
      by_cases hs : m ^ 5 ≤ N ^ 3
      · rw [if_pos hs, sub_self, mul_zero]
        exact mul_nonneg hm0 (by exact_mod_cast hgood m hm hg)
      · rw [if_neg hs, sub_zero, mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hstrong m hm hg (lt_of_not_ge hs)) hm0
    · rw [if_neg (show ¬ ((N-m).Prime ∧ good m) from fun h => hg h.2)]
      by_cases hs : m ^ 5 ≤ N ^ 3
      · rw [if_pos hs]
        have hw : (-1 : ℝ) ≤ (weight N m : ℝ) := by exact_mod_cast hsmall m hm
        linarith [mul_le_mul_of_nonneg_left hw hm0]
      · rw [if_neg hs, sub_self, mul_zero]
        exact mul_nonneg hm0 (by exact_mod_cast hlarge m hm (lt_of_not_ge hs))
  · rw [if_neg hp, if_neg (show ¬ ((N-m).Prime ∧ good m) from fun h => hp h.1)]
    split_ifs <;> linarith

end Ideal
