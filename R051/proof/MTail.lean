import BuchstabSwitchingK2.TailPureGRH.EastTrackClosure
import BuchstabSwitchingK2.Sieve.RealToRatBridge
import MReindex

/-!
For the Bochner ray, retain the mass of the good shifts until the last step.
The sieve inputs come from the public K2 squarefree constant-weight ray bundle.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Ideal
open BuchstabSwitchingK2
open scoped Classical

open scoped BigOperators

/-- Test the rational inequality on singletons. Its coefficients are exactly
the ones in the real expansion, so this preserves the full analytic margin. -/
private theorem q248_real_balance_le_good
    (W : ℕ → ℝ) (N z y w_cut : ℕ)
    (hz : 2 ≤ z) (hzy : z ≤ y) (hwy : w_cut ≤ y) (hy : N ≤ y ^ 3)
    (hnn : ∀ p : ℕ, 0 ≤ W p) :
    weightedSwitchingBalance1p2WithS4Real W N z y w_cut ≤
      ∑ p ∈ goodRepresentations2 N, W p := by
  rw [weightedSwitchingBalance1p2WithS4Real_eq_sum_coeff]
  calc
    _ ≤ ∑ p ∈ Finset.range (max N y), (if p ∈ goodRepresentations2 N then W p else 0) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have single := weightedSwitchingBalance1p2WithS4_le_sum_good
        (fun n => if n = p then 1 else 0) N z y w_cut hz hzy hwy hy
        (fun n => by split <;> norm_num)
      rw [weightedSwitchingBalance1p2WithS4_eq_sum_coeff] at single
      have coeff : switchingWithS4Coeff N z y w_cut p ≤
          if p ∈ goodRepresentations2 N then (1 : ℚ) else 0 := by
        simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos hp] using single
      by_cases good : p ∈ goodRepresentations2 N
      · rw [if_pos good] at coeff ⊢
        have hc : (switchingWithS4Coeff N z y w_cut p : ℝ) ≤ 1 := by exact_mod_cast coeff
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (hnn p)
      · rw [if_neg good] at coeff ⊢
        have hc : (switchingWithS4Coeff N z y w_cut p : ℝ) ≤ 0 := by exact_mod_cast coeff
        simpa only [zero_mul] using mul_le_mul_of_nonneg_right hc (hnn p)
    _ ≤ _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p _ _ => hnn p)

set_option maxHeartbeats 1000000 in
/-- Keep the real lower bound in the proof of
`PureGRH.chen_above_sqfree_const_smooth_pure_grh`. -/
private theorem q248_squarefree_ray_mass
    {Φ : ℝ → ℝ} {δ Φ_max X₀ κ₁ κ₀ : ℝ} {r : RayCert}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hSmoothEF : CitedPremises.SmoothExplicitFormulaLiteraturePremise Φ X₀ κ₁ κ₀)
    (bundle : PureGRH.PureGRHSqfreeConstSieveLemmas Φ δ Φ_max X₀ κ₁ κ₀ r)
    {N : ℕ} (hN : r.X_LS ≤ N) (hEven : Even N) :
    (r.main_lb - r.err_ub : ℝ) * ((∫ t in (0 : ℝ)..1, Φ t) * (N : ℝ) / Real.log (N : ℝ)) ≤
      ∑ p ∈ goodRepresentations2 N, External.smoothedPrimeWeight Φ N p := by
  have hN2 : 2 ≤ N :=
    (by decide : 2 ≤ 4 * 10 ^ 18).trans ((RayCert.valid_sound bundle.ray_valid).1.trans hN)
  have hW : ∀ n : ℕ, 0 ≤ External.smoothedPrimeWeight Φ N n :=
    External.smoothedPrimeWeight_nonneg bundle.kernel.admissible N
  rcases bundle.ray_main hSmoothEF External.smoothedBilinearDispersion N hEven hN with
    ⟨z, y, w_cut, D_A, B_ub, L, U, hz2, hzy, hwy, hy3, hL_sqf, hU_sqf,
      hX₀, hDA20, hDA_sqrt, hL_le, hU_le, hB_le, hmain⟩
  have hu0 : ∀ q ∈ midPrimes N z y, (0 : ℚ) ≤ 1 / 2 := fun _ _ => by norm_num
  have hu1 : ∀ q ∈ midPrimes N z y, (1 / 2 : ℚ) ≤ 1 := fun _ _ => by norm_num
  have hrem := External.abs_combined_rem_le_of_smoothEF_sqfree
    hGRH hSmoothEF bundle.kappa1_nn bundle.kappa0_nn hEven hX₀
    (fun _ => 1 / 2) hu0 hu1 L U hL_sqf hU_sqf D_A hDA20 hDA_sqrt hL_le hU_le
  have hcard := External.card_combinedModuli_le_sqfree
    hEven L U hL_sqf hU_sqf D_A hDA20 hL_le hU_le
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hdef := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcard bundle.kernel.phi_max_nn) hlog
  have hcomb := External.combined_prime_sieve_lower bundle.kernel.admissible
    bundle.kernel.phi_ub bundle.kernel.phi_max_nn hN2 (fun _ => 1 / 2) hu0 hu1 L U
  have hsq := External.sum_midPrimes_squareDivisible_le (Y := y)
    bundle.kernel.admissible bundle.kernel.phi_ub bundle.kernel.phi_max_nn hN2 hz2
  have hbonus : 0 ≤ ∑ p ∈ s4Shifted N z w_cut, External.smoothedPrimeWeight Φ N p :=
    Finset.sum_nonneg fun p _ => hW p
  have hhalf :
      (∑ q ∈ midPrimes N z y, ((1 / 2 : ℚ) : ℝ) *
          ∑ p ∈ divisibleSievedShifted N z q, External.smoothedPrimeWeight Φ N p) =
        (1 / 2 : ℝ) * ∑ q ∈ midPrimes N z y,
          ∑ p ∈ divisibleSievedShifted N z q, External.smoothedPrimeWeight Φ N p := by
    rw [Finset.mul_sum]
    norm_num
  rw [hhalf] at hcomb
  apply le_trans _ (q248_real_balance_le_good
    (External.smoothedPrimeWeight Φ N) N z y w_cut hz2 hzy hwy hy3 hW)
  unfold weightedSwitchingBalance1p2WithS4Real
  rw [Finset.sum_add_distrib]
  linarith only [hmain, hrem, hdef, hcomb, hsq, hbonus, hB_le]

open TailPureGRH

private theorem q248_tail_log {N : ℕ} (hN : 10 ^ 25000 ≤ N) :
    (57564 : ℝ) ≤ Real.log (N : ℝ) := by
  have hpow : (10 : ℝ) ^ (25000 : ℝ) ≤ (N : ℝ) := by
    have h : (10 : ℝ) ^ (25000 : ℕ) ≤ (N : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hN
    simpa only [Nat.cast_ofNat] using
      ((Real.rpow_natCast (10 : ℝ) 25000).le.trans h)
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow
  rw [Real.log_rpow (by norm_num)] at hlog
  linarith only [hlog, log_ten_ge]

/-- The cubic Taylor term pays for every square, including the unit. -/
private theorem q248_tail_square_cost {x : ℝ} (hx : 0 < x) (hl : 57564 ≤ Real.log x) :
    Real.sqrt x * ((47 / 10 : ℝ) * Real.log x) < 1 / 200 * (x / Real.log x) := by
  have hpos : 0 < Real.log x := by linarith
  have ht : 0 ≤ Real.log x / 2 := by positivity
  have cubic : (Real.log x / 2) ^ 3 / 6 ≤ Real.exp (Real.log x / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg ht 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    have hnn : 0 ≤ 1 + Real.log x / 2 + (Real.log x / 2) ^ 2 / 2 := by positivity
    linarith only [hsum, hnn]
  have hroot : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    congr 1
    ring
  rw [hroot] at cubic
  have hlarge : (940 : ℝ) * Real.log x ^ 2 < Real.sqrt x := by
    have hgap : 45120 < Real.log x := by linarith
    have hmul := mul_lt_mul_of_pos_right hgap (pow_pos hpos 2)
    linarith only [cubic, hmul]
  rw [← mul_div_assoc]
  apply (lt_div_iff₀ hpos).mpr
  linarith only [mul_lt_mul_of_pos_left hlarge (Real.sqrt_pos.mpr hx), Real.sq_sqrt hx.le]


private theorem tail_bad_card (N : ℕ) :
    (((goodRepresentations2 N).filter (fun p => ¬ good (N - p))).card : ℝ) ≤
    Real.sqrt (N : ℝ) := by
  have hsub : ((goodRepresentations2 N).filter (fun p => ¬ good (N - p))) ⊆
      (Finset.Icc 1 (Nat.sqrt N)).image (fun i : ℕ => N - i * i) := by
    intro p hmem
    obtain ⟨hp, hnone⟩ := Finset.mem_filter.mp hmem
    simp only [goodRepresentations2, Finset.mem_filter, Finset.mem_range] at hp
    let m := N - p
    have hsq : ∃ q : ℕ, 1 ≤ q ∧ m = q * q := by
      have hprod : m.primeFactorsList.prod = m :=
        Nat.prod_primeFactorsList (Nat.sub_pos_of_lt hp.1).ne'
      have hlen : m.primeFactorsList.length ≤ 2 := hp.2.2
      match hL : m.primeFactorsList with
      | [] =>
        rw [hL] at hprod
        exact ⟨1, le_rfl, by simpa using hprod.symm⟩
      | [q] =>
        have hq : q.Prime :=
          Nat.prime_of_mem_primeFactorsList (show q ∈ m.primeFactorsList by rw [hL]; simp)
        have hqm : m = q := by rw [hL] at hprod; simpa using hprod.symm
        exact (hnone (Or.inl (show m.Prime by rw [hqm]; exact hq))).elim
      | [q, r] =>
        have hq : q.Prime :=
          Nat.prime_of_mem_primeFactorsList (show q ∈ m.primeFactorsList by rw [hL]; simp)
        have hr : r.Prime :=
          Nat.prime_of_mem_primeFactorsList (show r ∈ m.primeFactorsList by rw [hL]; simp)
        have hqr : m = q * r := by rw [hL] at hprod; simpa using hprod.symm
        rcases lt_trichotomy q r with hlt | heq | hgt
        · exact (hnone (Or.inr ⟨q, r, hq, hr, hlt, hqr⟩)).elim
        · exact ⟨q, hq.one_le, by rw [hqr, heq]⟩
        · exact (hnone (Or.inr ⟨r, q, hr, hq, hgt, hqr.trans (Nat.mul_comm q r)⟩)).elim
      | _ :: _ :: _ :: _ =>
        simp [hL] at hlen
    obtain ⟨q, hq, hqm⟩ := hsq
    have hqN : q * q ≤ N := hqm.ge.trans (Nat.sub_le N p)
    exact Finset.mem_image.mpr
      ⟨q, Finset.mem_Icc.mpr ⟨hq, Nat.le_sqrt.mpr hqN⟩,
       by change N - q * q = p; rw [← hqm]; exact Nat.sub_sub_self hp.1.le⟩
  have hcard : ((goodRepresentations2 N).filter (fun p => ¬ good (N - p))).card ≤ Nat.sqrt N := by
    simpa using (Finset.card_le_card hsub).trans Finset.card_image_le
  have hroot : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le N
  exact le_trans (show
    (((goodRepresentations2 N).filter (fun p => ¬ good (N - p))).card : ℝ) ≤ (Nat.sqrt N : ℝ) by exact_mod_cast hcard) hroot

private theorem tail_point {N p : ℕ} (hp : p ∈ goodRepresentations2 N) :
    External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p ≤
      Real.log (N : ℝ) * (47 / 10) ∧
    External.smoothedPrimeWeight SmoothExplicitFormula.bochnerKernel N p ≤
      (235 * Real.log (N : ℝ) / (N : ℝ)) * ((N - p : ℕ) : ℝ) := by
  have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have prime : p.Prime := (Finset.mem_filter.mp hp).2.1
  have hlogp : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast prime.one_le)
  have hle : Real.log (p : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by exact_mod_cast prime.pos) (by exact_mod_cast hpN.le)
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (lt_trans prime.pos hpN)
  have hn := hlogp.trans hle
  unfold External.smoothedPrimeWeight
  have hi := (mul_le_mul_of_nonneg_left
    (SmoothExplicitFormula.bochnerKernel_le ((p : ℝ) / (N : ℝ))) hlogp).trans
      (mul_le_mul_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 47 / 10))
  refine ⟨hi, ?_⟩
  by_cases h : (49 : ℝ) / 50 ≤ (p : ℝ) / (N : ℝ)
  · rw [SmoothExplicitFormula.bochnerKernel_supp_hi _ h, mul_zero]
    positivity
  · apply hi.trans
    rw [Nat.cast_sub hpN.le, div_mul_eq_mul_div]
    apply (le_div_iff₀ hpos).mpr
    have low := (div_lt_iff₀ hpos).mp (lt_of_not_ge h)
    linarith only [mul_le_mul_of_nonneg_left low.le hn]

private theorem tail_algebra {x S : ℝ} (hx : 0 < x) (hl : 57564 ≤ Real.log x)
    (hm : 1 / 100 * (x / Real.log x) ≤
      (235 * Real.log x / x) * S + Real.sqrt x * (Real.log x * (47 / 10))) :
    x ^ 2 / (47000 * Real.log x ^ 2) < S := by
  have lp : 0 < Real.log x := by linarith
  have h : 1 / 200 * (x / Real.log x) < (235 * Real.log x / x) * S := by
    linarith only [hm, q248_tail_square_cost hx hl]
  field_simp at h ⊢
  linarith only [h]

set_option maxHeartbeats 1200000 in
theorem tail_mass {N : ℕ} (hGRH : CitedPremises.UpstreamGRHPremise)
    (hN : 10 ^ 25000 ≤ N) (hEven : Even N) :
    (N : ℝ)^2 / (47000 * Real.log (N : ℝ)^2) <
    ∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0 := by
  have bundle := bochner_sqfree_const_sieveLemmas_of_B_side hGRH
    (smoothedBSet_selberg_upper_tail_1e25000 hGRH)
  have hmass := q248_squarefree_ray_mass hGRH
    SmoothExplicitFormula.bochnerKernel_smoothExplicitFormula bundle
    (show pureGRHTailRayCert.X_LS ≤ N from hN) hEven
  have hdiff : (pureGRHTailRayCert.main_lb - pureGRHTailRayCert.err_ub : ℝ) = 1 / 100 := by
    unfold pureGRHTailRayCert RayCert.main_lb RayCert.err_ub
    push_cast
    norm_num
  rw [hdiff, SmoothExplicitFormula.integral_bochnerKernel, one_mul] at hmass
  have hlog := q248_tail_log hN
  have hpos : 0 < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (pow_pos (by decide : (0 : ℕ) < 10) 25000) hN)
  have hl : 0 < Real.log (N : ℝ) := by linarith only [hlog]
  apply tail_algebra hpos hlog
  apply hmass.trans
  rw [← Finset.sum_filter_add_sum_filter_not (goodRepresentations2 N)
    (fun p => good (N - p))]
  apply add_le_add
  · let s := (goodRepresentations2 N).filter (fun p => good (N - p))
    have hs : ∀ p ∈ s, p.Prime ∧ 2 ≤ N - p ∧ good (N - p) := by
      intro p hp
      obtain ⟨hmem, hg⟩ := Finset.mem_filter.mp hp
      refine ⟨(Finset.mem_filter.mp hmem).2.1, ?_, hg⟩
      rcases hg with h | ⟨q,r,hq,hr,_,he⟩
      · exact h.two_le
      · rw [he]
        exact hq.two_le.trans (Nat.le_mul_of_pos_right q hr.pos)
    apply le_trans _ (mul_le_mul_of_nonneg_left (shift_mass_le s hs)
      (by positivity : 0 ≤ 235 * Real.log (N : ℝ) / (N : ℝ)))
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (tail_point (Finset.mem_filter.mp hp).1).2
  · apply le_trans _ (mul_le_mul_of_nonneg_right (tail_bad_card N)
      (by positivity : 0 ≤ Real.log (N : ℝ) * (47 / 10)))
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => (tail_point (Finset.mem_filter.mp hp).1).1

#print axioms tail_mass
end Ideal

