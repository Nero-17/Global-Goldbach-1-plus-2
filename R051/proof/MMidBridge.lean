import MMid
import BVolume
import BGapConditional

namespace Ideal
open scoped Classical

theorem mid_mass_of_G {N Z : ℕ} (hN : 2628072000000 ≤ N)
    (hu : N < 4002000000000000000) (hz : Z ≤ 59)
    (hg : OnePlusTwoGRH.normalizer N Z / 1000 ≤ OnePlusTwoGRH.G N Z) :
    (N : ℝ)^2 / 2580000 ≤
      ∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0 := by
  let s := (OnePlusTwoGRH.candidates N Z).filter fun p => (N-p).primeFactorsList.length ≤ 2
  have hs : ∀ p ∈ s, p < N ∧ p.Prime ∧ (N-p).primeFactorsList.length ≤ 2 := by
    intro p hp
    obtain ⟨hc,hlen⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hprime,_⟩ := Finset.mem_filter.mp hc
    exact ⟨(Finset.mem_Ico.mp hi).2, hprime, hlen⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : Real.log (N : ℝ) ≤ 43 := by
    have hn' : (N : ℝ) ≤ (2 : ℝ)^62 := by exact_mod_cast (show N ≤ 2^62 by omega)
    have h := Real.log_le_log hn hn'
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h,Real.log_two_lt_d9]
  have hlogs (p : ℕ) (hp : p ∈ s) : 0 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 43 := by
    obtain ⟨hlt,hp',_⟩ := hs p hp
    exact ⟨Real.log_nonneg (by exact_mod_cast hp'.one_le),
      (Real.log_le_log (by exact_mod_cast hp'.pos) (by exact_mod_cast hlt.le)).trans hlog⟩
  refine mid_mass hN s (OnePlusTwoGRH.weight N) hs ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpl0,hpl⟩ := hlogs p hp
    unfold OnePlusTwoGRH.weight
    dsimp only
    refine le_trans (b := Real.log (p : ℝ) * (1/4)) (mul_le_mul_of_nonneg_left ?_ hpl0)
      (by linarith only [hpl])
    split
    · nlinarith only [sq_nonneg ((p : ℝ)/N-1/2)]
    · norm_num
  · intro p hp
    obtain ⟨hpl0,hpl⟩ := hlogs p hp
    have hpN := (hs p hp).1.le
    unfold OnePlusTwoGRH.weight
    dsimp only
    split
    · rename_i h
      have h₁ : (p : ℝ)/N * (1 - (p : ℝ)/N) ≤ 1 - (p : ℝ)/N :=
        mul_le_of_le_one_left (sub_nonneg.mpr h.2) h.2
      calc
        _ ≤ 43 * (1 - (p : ℝ)/N) * N := by
          apply mul_le_mul_of_nonneg_right _ hn.le
          exact le_trans (mul_le_mul_of_nonneg_left h₁ hpl0)
            (mul_le_mul_of_nonneg_right hpl (sub_nonneg.mpr h.2))
        _ = _ := by
          rw [Nat.cast_sub hpN, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hn.ne']
    · simp only [mul_zero, zero_mul]
      positivity
  · have hv := OnePlusTwoGRH.volume_lower_of_le_q248 N (z := Z) (by omega)
    have hp := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) N)
    have heq : OnePlusTwoGRH.G N Z = ∑ p ∈ s, OnePlusTwoGRH.weight N p := by
      simp [s, OnePlusTwoGRH.G, OnePlusTwoGRH.good, Finset.sum_filter, mul_ite]
    rw [← heq]
    unfold OnePlusTwoGRH.normalizer at hg
    linarith only [hg,hp]

theorem mid_mass_of_cells (cells : OnePlusTwoGRH.BGap.Conditional.Inputs)
    (grh : OnePlusTwoGRH.GRH) (N : ℕ) (he : Even N)
    (hN : 2628072000000 ≤ N) (hu : N < 4002000000000000000) :
    (N : ℝ)^2 / 2580000 ≤
      ∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0 := by
  obtain ⟨z,hz,hg⟩ := OnePlusTwoGRH.BGap.Conditional.weighted cells grh N hN hu he
  exact mid_mass_of_G hN hu hz hg

end Ideal
