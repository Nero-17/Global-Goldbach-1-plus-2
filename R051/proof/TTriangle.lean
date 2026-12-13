import WDefs

namespace Ideal
open Finset

private theorem twice_triangle (M : ℕ) (hM : 1 ≤ M) :
    2 * (∑ m ∈ Finset.Icc 2 M, (m : ℝ)) = (M : ℝ)^2 + M - 2 := by
  induction M, hM using Nat.le_induction with
  | base =>
    have he : Finset.Icc (2 : ℕ) 1 = ∅ := by
      ext m
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]
      omega
    rw [he, Finset.sum_empty]
    norm_num
  | succ M hM ih =>
    have hi : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : M + 1 ∉ Finset.Icc 2 M := by simp
    rw [hi, Finset.sum_insert hn]
    push_cast
    linarith

private theorem triangle_bound (s : Finset ℕ) (hs : s.Nonempty)
    (hlo : ∀ m ∈ s, 2 ≤ m) :
    (∑ m ∈ s, (m : ℝ)) * 16 ≤ 9 * (s.max' hs : ℝ)^2 := by
  have hm := hlo _ (Finset.max'_mem s hs)
  have hsub : s ⊆ Finset.Icc 2 (s.max' hs) := by
    intro m h
    exact Finset.mem_Icc.mpr ⟨hlo m h, Finset.le_max' s m h⟩
  have hsum : (∑ m ∈ s, (m : ℝ)) ≤ ∑ m ∈ Finset.Icc 2 (s.max' hs), (m : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  have ht := twice_triangle (s.max' hs) (by omega)
  linarith [sq_nonneg ((s.max' hs : ℝ) - 4)]

theorem triangle (N : ℕ) :
    (∑ m ∈ Finset.Icc 2 N, if m ^ 5 ≤ N ^ 3 then (m : ℝ) else 0) ^ 5 * 16 ^ 5 ≤
      9 ^ 5 * (N : ℝ)^6 := by
  rw [← Finset.sum_filter]
  let s := (Finset.Icc 2 N).filter (fun m => m ^ 5 ≤ N ^ 3)
  change (∑ m ∈ s, (m : ℝ)) ^ 5 * 16 ^ 5 ≤ 9 ^ 5 * (N : ℝ)^6
  by_cases hs : s.Nonempty
  · have hlo : ∀ m ∈ s, 2 ≤ m := fun _ h =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
    have hm : (s.max' hs) ^ 5 ≤ N ^ 3 :=
      (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hr : (s.max' hs : ℝ) ^ 5 ≤ (N : ℝ) ^ 3 := by exact_mod_cast hm
    rw [← mul_pow]
    calc
      _ ≤ (9 * (s.max' hs : ℝ)^2)^5 :=
        pow_le_pow_left₀ (by positivity) (triangle_bound s hs hlo) 5
      _ = 9 ^ 5 * ((s.max' hs : ℝ) ^ 5) ^ 2 := by ring
      _ ≤ 9 ^ 5 * ((N : ℝ) ^ 3) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) (by norm_num)
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, zero_pow (by decide : 5 ≠ 0), zero_mul]
    positivity

theorem triangle2 (N : ℕ) :
    (∑ m ∈ Finset.Icc 2 N, if m ^ 2 ≤ N then (m : ℝ) else 0) * 16 ≤
      9 * (N : ℝ) := by
  rw [← Finset.sum_filter]
  let s := (Finset.Icc 2 N).filter (fun m => m ^ 2 ≤ N)
  change (∑ m ∈ s, (m : ℝ)) * 16 ≤ 9 * (N : ℝ)
  by_cases hs : s.Nonempty
  · have hlo : ∀ m ∈ s, 2 ≤ m := fun _ h =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
    have hm : (s.max' hs) ^ 2 ≤ N :=
      (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hr : (s.max' hs : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hm
    exact (triangle_bound s hs hlo).trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, zero_mul]
    positivity

end Ideal
