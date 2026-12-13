import FOdd
import FLower
import FUpper
import MFactor8

namespace Ideal

private theorem factor8_multiplier {L x Q s : ℝ} (hL : 42 ≤ L)
    (hx : L / 5 ≤ x) (hx' : x ≤ 3 * L / 10) (hQ : 0 ≤ Q)
    (hs : s ≤ 2 / 5 * L) (hf : Q * (4 * x - s) ≤ 4 * x + 4 * x ^ 2) :
    Q ≤ L / 2 := by
  apply le_of_mul_le_mul_right _ (show 0 < 4 * x - 2 / 5 * L by linarith)
  calc
    Q * (4 * x - 2 / 5 * L) ≤ Q * (4 * x - s) :=
      mul_le_mul_of_nonneg_left (by linarith only [hs]) hQ
    _ ≤ 4 * x + 4 * x ^ 2 := hf
    _ ≤ L / 2 * (4 * x - 2 / 5 * L) := by
      have h0 : 0 ≤ L := by linarith only [hL]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),
        mul_nonneg h0 (sub_nonneg.mpr hL), hx', h0]

/-- The cutoff permits the original finite harmonic bounds at M^4. -/
theorem sieve_product_lower8 (L : ℝ) (hL : 42 ≤ L) (S : Finset ℕ)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ 3 ≤ q ∧ (q : ℝ) ≤ Real.exp (3 * L / 10)) :
    1 / L ≤ ∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1)) := by
  let M := Nat.floor (Real.exp (3 * L / 10))
  have hM : 1 ≤ M := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_exp (by linarith only [hL])
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hmp : 0 < (M : ℝ) := by linarith only [hMR]
  have hx : L / 5 ≤ Real.log (M : ℝ) := by
    have hu : Real.exp (3 * L / 10) ≤ 2 * (M : ℝ) := by
      have hh : Real.exp (3 * L / 10) < (M : ℝ) + 1 :=
        Nat.lt_floor_add_one (Real.exp (3 * L / 10))
      linarith only [hh, hMR]
    have hl := Real.log_le_log (Real.exp_pos _) hu
    rw [Real.log_exp, Real.log_mul (by norm_num) hmp.ne'] at hl
    linarith only [hl, hL, Real.log_two_lt_d9]
  have hx' : Real.log (M : ℝ) ≤ 3 * L / 10 := by
    have hm : (M : ℝ) ≤ Real.exp (3 * L / 10) := Nat.floor_le (Real.exp_pos _).le
    exact (Real.log_le_log hmp hm).trans_eq (Real.log_exp _)
  have hodd : ∀ q ∈ S, 3 ≤ q ∧ Odd q := by
    intro q hq
    obtain ⟨hp, h3, _⟩ := hs q hq
    exact ⟨h3, hp.odd_of_ne_two (by omega)⟩
  have hcombined := odd_prod_bound S hodd
  rw [Finset.prod_mul_distrib] at hcombined
  have hv : 0 ≤ ∏ q ∈ S, (1 - 1 / ((q : ℝ) - 1)) := by
    refine Finset.prod_nonneg ?_
    intro q hq
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (hs q hq).2.1
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)).mpr
    linarith
  have hQ : 0 ≤ ∏ q ∈ S, (1 + 1 / (q : ℝ)) := by
    refine Finset.prod_nonneg ?_
    intro q hq
    positivity
  have hsum := factor8_sum_le hM hL hx' S
    (fun q hq => ⟨(hs q hq).1, Nat.le_floor (hs q hq).2.2⟩)
  have hf := (F_lower M S hM (fun q hq => ⟨(hs q hq).1, (hs q hq).2.1⟩)).trans
    (F_upper M hM)
  have hbound := factor8_multiplier hL hx hx' hQ hsum hf
  apply (div_le_iff₀ (by linarith only [hL] : 0 < L)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hbound hv, hcombined]

end Ideal
#print axioms Ideal.sieve_product_lower8
