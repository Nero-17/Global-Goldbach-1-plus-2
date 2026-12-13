import Mathlib

open scoped BigOperators

namespace Ideal

lemma odd_prod (k : ℕ) :
    (∏ j ∈ Finset.Icc 1 k, (1 - (1 : ℝ)/(2*(j : ℝ))) * (1 + 1/(2*(j : ℝ)+1))) =
      ((k : ℝ)+1)/(2*(k : ℝ)+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [h, Finset.prod_insert (by simp), ih]
    push_cast
    field_simp
    <;> ring

lemma odd_prod_bound (S : Finset ℕ) (hs : ∀ q ∈ S, 3 ≤ q ∧ Odd q) :
    (1 : ℝ)/2 ≤ ∏ q ∈ S, (1 - 1/((q : ℝ)-1)) * (1 + 1/(q : ℝ)) := by
  let k := S.sup id
  let T := (Finset.Icc 1 k).image (fun j : ℕ => 2*j+1)
  let f : ℕ → ℝ := fun q => (1 - 1/((q : ℝ)-1)) * (1 + 1/(q : ℝ))
  have sub : S ⊆ T := by
    intro q hq
    have hle : q ≤ k := Finset.le_sup (f := id) hq
    obtain ⟨h3,j,hj⟩ := hs q hq
    refine Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ?_, ?_⟩ <;> omega
  have bounds (q : ℕ) (hq : q ∈ T) : 0 ≤ f q ∧ f q ≤ 1 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
    have h1 : 1 ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    dsimp [f]
    push_cast
    rw [add_sub_cancel_right]
    have hjpos : 0 < (j : ℝ) := by linarith
    constructor
    · apply mul_nonneg _ (by positivity)
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    · field_simp
      <;> nlinarith
  have full : (∏ q ∈ T, f q) = ((k : ℝ)+1)/(2*(k : ℝ)+1) := by
    dsimp only [T]
    rw [Finset.prod_image]
    · refine Eq.trans ?_ (odd_prod k)
      apply Finset.prod_congr rfl
      intro j _
      dsimp [f]
      push_cast
      rw [add_sub_cancel_right]
    · intro i _ j _ h
      dsimp at h
      omega
  change (1 : ℝ)/2 ≤ ∏ q ∈ S, f q
  calc
    (1 : ℝ)/2 ≤ ((k : ℝ)+1)/(2*(k : ℝ)+1) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
      linarith
    _ = ∏ q ∈ T, f q := full.symm
    _ ≤ ∏ q ∈ S, f q := by
      refine Finset.prod_le_prod_of_subset_of_le_one₀ sub (fun q hq => ?_) (fun q hq _ => ?_)
      · first | exact (bounds q hq).1 | exact (bounds q (sub hq)).1
      · exact (bounds q hq).2

end Ideal


