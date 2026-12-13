import MVolume8
import FHigh
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget

namespace Ideal
open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs
open scoped Classical

private theorem mass_of_volume8 (x A X V : ℝ) (hx : 0 < x) (hl : 0 < Real.log x)
    (hX : x / 6 ≤ X) (hV : 1 / Real.log x ≤ V)
    (hcell : 1 / 10000000000 * (X * V) ≤ Real.log x / x * A) :
    x ^ 2 / (6 * 10 ^ 10 * (Real.log x) ^ 2) ≤ A := by
  apply le_of_mul_le_mul_left _ (div_pos hl hx)
  calc
    _ = 1 / 10000000000 * (x / 6 * (1 / Real.log x)) := by
      field_simp
      <;> ring
    _ ≤ 1 / 10000000000 * (X * V) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hX hV (by positivity) ((by positivity : 0 ≤ x / 6).trans hX)
    _ ≤ _ := hcell

theorem cell_mass_bound8 (N : ℕ) (A : ℝ) (hN : 4 * 10 ^ 18 ≤ N) (heven : Even N)
    (hlog : (4283 / 100 : ℝ) ≤ Real.log (N : ℝ))
    (hcell : ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log N / (N : ℝ) * A) :
    (N : ℝ) ^ 2 / (6 * 10 ^ 10 * (Real.log N) ^ 2) ≤ A := by
  obtain ⟨Z, mode, hZ, hZN, hg⟩ := hcell
  have hn : (4 * 10 ^ 18 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N : ℝ) := by linarith
  have hvol : (N : ℝ) / 6 ≤ modeVolumeX mode (N : ℝ) := by
    cases mode <;> norm_num [modeVolumeX, modeNormConst] <;> linarith
  have hprod : 1 / Real.log N ≤ sieveVolume N Z := by
    unfold sieveVolume
    apply sieve_product_lower8 (Real.log (N : ℝ)) (by linarith only [hlog])
    intro q hq
    obtain ⟨hr, hp, hnd⟩ := Finset.mem_filter.mp hq
    have h2 : q ≠ 2 := fun h => hnd (h ▸ even_iff_two_dvd.mp heven)
    have hq2 := hp.two_le
    have hqf : q ≤ Nat.floor Z := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    have hqr : (q : ℝ) ≤ Z :=
      (Nat.cast_le.mpr hqf).trans (Nat.floor_le (by linarith only [hZ]))
    have hbound := Real.exp_le_exp.mpr hZN
    rw [Real.exp_log (by linarith only [hZ] : 0 < Z)] at hbound
    exact ⟨hp, by omega, hqr.trans hbound⟩
  apply mass_of_volume8 _ A _ _ hpos (by linarith only [hlog]) hvol hprod
  simpa only [SCALE, Int.cast_ofNat] using hg

end Ideal
