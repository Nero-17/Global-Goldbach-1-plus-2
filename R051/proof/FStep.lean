import Mathlib

noncomputable section
open Finset
namespace Ideal

def F (N : ℕ) (T : Finset ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 (N^4)).filter (fun m => ∀ q ∈ T, ¬ q ∣ m),
    max (t - Real.log m) 0 / (m : ℝ)

theorem F_step (N : ℕ) (T : Finset ℕ) (q : ℕ) (t : ℝ)
    (hN : 1 ≤ N) (hq : q.Prime) (hqt : q ∉ T)
    (ht : t ≤ 4 * Real.log N) (hT : ∀ p ∈ T, Nat.Prime p) :
    F N T t ≥ F N (insert q T) t +
      F N (insert q T) (t - Real.log q) / (q : ℝ) := by
  let A := (Finset.Icc 1 (N^4)).filter (fun m => ∀ p ∈ insert q T, ¬ p ∣ m)
  let B := A.filter (fun m => q*m ≤ N^4)
  let D := (Finset.Icc 1 (N^4)).filter (fun m => ∀ p ∈ T, ¬ p ∣ m)
  let f : ℕ → ℝ := fun m => max (t - Real.log m) 0 / (m : ℝ)
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hlog (m : ℕ) (hm : m ∈ A) :
      Real.log ((q*m : ℕ) : ℝ) = Real.log q + Real.log m := by
    have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    rw [Nat.cast_mul, Real.log_mul hq0.ne' hm0.ne']
  have hrescale :
      F N (insert q T) (t - Real.log q) / (q : ℝ) =
        ∑ m ∈ B, f (q*m) := by
    change (∑ m ∈ A, max (t - Real.log q - Real.log m) 0 / (m : ℝ)) /
      (q : ℝ) = ∑ m ∈ A.filter (fun m => q*m ≤ N^4), f (q*m)
    rw [Finset.sum_div]
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    have heq : max (t - Real.log q - Real.log m) 0 / (m : ℝ) / (q : ℝ) =
        f (q*m) := by
      dsimp only [f]
      rw [hlog m hm, Nat.cast_mul, show t - Real.log q - Real.log m = t - (Real.log q + Real.log m) by ring]
      simp only [div_eq_mul_inv, mul_inv_rev]
      <;> ring
    rw [heq]
    split
    · rfl
    · rename_i hlarge
      have hNN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hle : (N : ℝ)^4 ≤ ((q*m : ℕ) : ℝ) := by
        exact_mod_cast (le_of_lt (lt_of_not_ge hlarge))
      have hlogle := Real.log_le_log (by positivity : 0 < (N : ℝ)^4) hle
      rw [Real.log_pow] at hlogle
      simp only [Nat.cast_ofNat] at hlogle
      have hneg : t - Real.log ((q*m : ℕ) : ℝ) ≤ 0 := sub_nonpos.mpr (ht.trans hlogle)
      dsimp only [f]
      rw [max_eq_right hneg, zero_div]
  have hd : Disjoint A (B.image (fun m => q*m)) := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn hi
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hn).2 q (Finset.mem_insert_self _ _) (dvd_mul_right q m)
  have hsub : A ∪ B.image (fun m => q*m) ⊆ D := by
    intro n hn
    rcases Finset.mem_union.mp hn with ha | hi
    · obtain ⟨hm, havoid⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨hm, fun p hp => havoid p (Finset.mem_insert_of_mem hp)⟩
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hma, hbound⟩ := Finset.mem_filter.mp hm
      obtain ⟨hmI, havoid⟩ := Finset.mem_filter.mp hma
      have hmpos : 0 < m := (Finset.mem_Icc.mp hmI).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq.pos hmpos, hbound⟩, ?_⟩
      intro p hp hdiv
      rcases (hT p hp).dvd_mul.mp hdiv with hpq | hpm
      · have heq := (Nat.prime_dvd_prime_iff_eq (hT p hp) hq).mp hpq
        exact hqt (heq ▸ hp)
      · exact havoid p (Finset.mem_insert_of_mem hp) hpm
  have hinj : Set.InjOn (fun m : ℕ => q*m) (B : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left hq.pos hab
  rw [hrescale]
  change (∑ n ∈ D, f n) ≥ (∑ n ∈ A, f n) + ∑ m ∈ B, f (q*m)
  have hs : ∑ n ∈ A ∪ B.image (fun m => q*m), f n ≤ ∑ n ∈ D, f n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n _ _
    exact div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  rw [Finset.sum_union hd, Finset.sum_image hinj] at hs
  exact hs

end Ideal



