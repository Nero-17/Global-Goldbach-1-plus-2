import MCell8
import MTail
import MKFine8
import MKCoarse8

namespace Ideal
open BuchstabSwitchingK2
open scoped Classical

private theorem high8_start_log : (4283 / 100 : ℝ) < Real.log (4000000000000000000 : ℝ) := by
  have hn : (2 : ℕ)^61 * 100431^128 ≤ 4000000000000000000 * 100000^128 := by decide +kernel
  have hx : (2 : ℝ)^61 * (100431 / 100000 : ℝ)^128 ≤ 4000000000000000000 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact_mod_cast hn
  have hu := Real.log_le_log (by positivity) hx
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hu
  have hl := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 100431 / 100000 by norm_num)
  norm_num only [Nat.cast_ofNat] at hu
  linarith only [Real.log_two_gt_d9, hl, hu]

theorem high_strengthened8 (N : ℕ) (he : Even N) (hN : 4*10^18 ≤ N)
    (grh : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise) :
    (N : ℝ)^2 / (6 * 10^10 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0) := by
  have hx : (4*10^18 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : (4283 / 100 : ℝ) ≤ Real.log (N : ℝ) :=
    high8_start_log.le.trans (Real.log_le_log (by norm_num) (by linarith only [hx]))
  have ha : (N : ℝ)^2 / (6 * 10^10 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0) := by
    by_cases h1600 : N ≤ 10 ^ 1600
    · exact cell_mass_bound8 N _ hN he hL
        (FiniteSlabs.mass8_fine_log grh N he hL
          (FiniteSlabs.log_le_3685_of_le_1e1600 h1600))
    by_cases h25000 : N ≤ 10 ^ 25000
    · exact cell_mass_bound8 N _ hN he hL
        (FiniteSlabs.mass8_coarse grh N (Nat.le_of_not_ge h1600) h25000 he)
    have hl : 0 < Real.log (N : ℝ) := by linarith only [hL]
    apply le_trans _ (tail_mass grh (Nat.le_of_not_ge h25000) he).le
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (by norm_num : (47000 : ℝ) ≤ 6*10^10) (sq_nonneg _))
  exact ha

theorem high_inputs8 (N : ℕ) (he : Even N) (hN : 4*10^18 ≤ N)
    (grh : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise) :
    (N : ℝ)^2 / (25 * 10^10 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0) ∧
    8^5 * (N : ℝ)^6 ≤ 5^5 *
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0)^5 := by
  have hx : (4*10^18 : ℝ) ≤ N := by exact_mod_cast hN
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith only [hx])
  have ha := high_strengthened8 N he hN grh
  have hb := le_trans (div_le_div_of_nonneg_left (sq_nonneg (N : ℝ))
    (by positivity : (0 : ℝ) < 6 * 10^10 * Real.log N ^ 2)
    (mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ)*10^10 ≤ 25*10^10)
      (sq_nonneg (Real.log N)))) ha
  exact ⟨hb, mass_power_bound N _ hx hb⟩

#print axioms high_strengthened8
#print axioms high_inputs8
end Ideal
