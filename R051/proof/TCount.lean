import WDefs

namespace Ideal
open scoped Classical

theorem count_bound (N : ℕ)
    (hbig : ∀ m ∈ Finset.Icc 2 N, good m → N ^ 3 < m ^ 5 → big N m) :
    (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0) -
    (∑ m ∈ Finset.Icc 2 N, if m ^ 5 ≤ N ^ 3 then (m : ℝ) else 0) ≤
    (N : ℝ) * (((Finset.Icc 2 N).filter fun m =>
      (N-m).Prime ∧ good m ∧ big N m).card : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ m ∈ Finset.Icc 2 N,
        if (N-m).Prime ∧ good m ∧ big N m then (N : ℝ) else 0 := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hmN : (m : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hm).2
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      by_cases h : (N-m).Prime ∧ good m
      · rw [if_pos h]
        by_cases hs : m ^ 5 ≤ N ^ 3
        · rw [if_pos hs, sub_self]
          split
          · exact hN0
          · exact le_rfl
        · have hb := hbig m hm h.2 (lt_of_not_ge hs)
          rw [if_neg hs, sub_zero, if_pos (And.intro h.1 (And.intro h.2 hb))]
          exact hmN
      · have h' : ¬ ((N-m).Prime ∧ good m ∧ big N m) :=
          fun hp => h ⟨hp.1, hp.2.1⟩
        rw [if_neg h, if_neg h']
        apply sub_le_self
        split
        · exact hm0
        · exact le_rfl
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

end Ideal
