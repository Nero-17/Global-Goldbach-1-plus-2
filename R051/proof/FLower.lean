import FStep

namespace Ideal

private theorem F_affine_step (P x y z : ℝ) (a : ℝ) (ha : 0 < a) :
    ((1 + 1 / a) * P) * (x - (y / (a + 1) + z)) =
      P * (x - z) + P * (x - y - z) / a := by
  have ha1 : 0 < a + 1 := by positivity
  field_simp
  <;> ring

private theorem F_lower_aux (N : ℕ) (hN : 1 ≤ N) (S T : Finset ℕ) (t : ℝ)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ 3 ≤ q)
    (hT : ∀ p ∈ T, Nat.Prime p) (hd : ∀ q ∈ S, q ∉ T)
    (ht : t ≤ 4 * Real.log N) :
    (∏ q ∈ S, (1 + 1 / (q : ℝ))) *
      (t - ∑ q ∈ S, Real.log q / ((q : ℝ) + 1)) ≤ F N T t := by
  induction S using Finset.induction_on generalizing T t with
  | empty =>
    have hm : 1 ∈ (Finset.Icc 1 (N ^ 4)).filter (fun m => ∀ q ∈ T, ¬ q ∣ m) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, ?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hN))
      · intro p hp hp1
        exact (hT p hp).ne_one (Nat.eq_one_of_dvd_one hp1)
    simp only [Finset.prod_empty, Finset.sum_empty, sub_zero, one_mul]
    unfold F
    calc
      t ≤ max (t - Real.log (1 : ℕ)) 0 / ((1 : ℕ) : ℝ) := by
        simpa using (le_max_left t (0 : ℝ))
      _ ≤ _ := Finset.single_le_sum
        (f := fun m : ℕ => max (t - Real.log m) 0 / (m : ℝ))
        (fun m _ => div_nonneg (le_max_right _ _) (Nat.cast_nonneg m)) hm
  | @insert q S hqS ih =>
    have hq := (hs q (Finset.mem_insert_self q S)).1
    have hqT := hd q (Finset.mem_insert_self q S)
    have hqs : 0 < (q : ℝ) := by exact_mod_cast hq.pos
    have hl : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.one_le)
    have hs' : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p :=
      fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hT' : ∀ p ∈ insert q T, Nat.Prime p := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact hq
      · exact hT p h
    have hd' : ∀ p ∈ S, p ∉ insert q T := by
      intro p hp h
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact hqS hp
      · exact hd p (Finset.mem_insert_of_mem hp) h'
    rw [Finset.prod_insert hqS, Finset.sum_insert hqS, F_affine_step _ _ _ _ _ hqs]
    exact (add_le_add (ih (insert q T) t hs' hT' hd' ht)
      (div_le_div_of_nonneg_right
        (ih (insert q T) (t - Real.log q) hs' hT' hd' ((sub_le_self _ hl).trans ht))
        hqs.le)).trans (F_step N T q t hN hq hqT ht hT)

theorem F_lower (N : ℕ) (S : Finset ℕ) (hN : 1 ≤ N)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ 3 ≤ q) :
    (∏ q ∈ S, (1 + 1 / (q : ℝ))) *
      (4 * Real.log N - ∑ q ∈ S, Real.log q / ((q : ℝ) + 1)) ≤
      F N {2} (4 * Real.log N) := by
  refine F_lower_aux N hN S {2} _ hs ?_ ?_ le_rfl
  · intro p hp
    rw [Finset.mem_singleton.mp hp]
    exact Nat.prime_two
  · intro q hq h
    have h3 := (hs q hq).2
    have h2 := Finset.mem_singleton.mp h
    omega

end Ideal
