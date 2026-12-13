import WDefs

namespace Ideal
open scoped Classical

theorem shift_mass_le {N : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 ≤ N - p ∧ good (N - p)) :
    (∑ p ∈ s, ((N - p : ℕ) : ℝ)) ≤
      ∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0 := by
  let f : ℕ → ℝ := fun m => if (N-m).Prime ∧ good m then (m : ℝ) else 0
  have hinj : Set.InjOn (fun p : ℕ => N - p) (↑s : Set ℕ) := by
    intro p hp q hq h
    change N - p = N - q at h
    have hp' := (hs p hp).2.1
    have hq' := (hs q hq).2.1
    omega
  have hsub : s.image (fun p => N - p) ⊆ Finset.Icc 2 N := by
    intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Icc.mpr ⟨(hs p hp).2.1, Nat.sub_le _ _⟩
  calc
    _ = ∑ m ∈ s.image (fun p => N - p), f m := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl ?_
      intro p hp
      obtain ⟨hp', hm, hg⟩ := hs p hp
      have he : N - (N - p) = p := by omega
      have hpr : (N - (N - p)).Prime := by rw [he]; exact hp'
      unfold f
      rw [if_pos (And.intro hpr hg)]
    _ ≤ ∑ m ∈ Finset.Icc 2 N, f m := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro m _ _
      unfold f
      split <;> positivity

end Ideal

