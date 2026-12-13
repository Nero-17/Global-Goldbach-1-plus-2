import WMain

namespace Ideal

theorem representation_of_weight_sum {N : ℕ}
    (h : 0 < ∑ m ∈ Finset.Icc 2 N,
      if (N - m).Prime then (m : ℝ) * (weight N m : ℝ) else 0) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q < r ∧ N = p + q * r) := by
  by_contra hf
  apply (not_le_of_gt h)
  apply Finset.sum_nonpos
  intro m hm
  obtain ⟨hm2, hmN⟩ := Finset.mem_Icc.mp hm
  by_cases hp : (N - m).Prime
  · rw [if_pos hp]
    apply mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
    suffices hw : weight N m ≤ 0 by exact_mod_cast hw
    by_contra! hw
    rcases weight_pos hm2 hmN hw with hq | ⟨q, r, hq, hr, hqr, he⟩
    · exact hf (.inl ⟨N - m, m, hp, hq, (Nat.sub_add_cancel hmN).symm⟩)
    · exact hf (.inr ⟨N - m, q, r, hp, hq, hr, hqr,
        by rw [← he, Nat.sub_add_cancel hmN]⟩)
  · simp [hp]

end Ideal

