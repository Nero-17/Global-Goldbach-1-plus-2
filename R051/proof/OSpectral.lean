import OnePlusTwoGRH.SharpSpectral

/- Adapted from Change of Basis, SharpSpectral.lean, 386c0473.
   The conductor bound depends only on the fixed sieve cutoffs.
   Scale the chain term before applying the original normalizer. -/
namespace Ideal
open OnePlusTwoGRH
open scoped BigOperators Classical

variable {o : OrdinaryParams}

theorem sharpLogN_le {N : ℕ} (ho : o.Valid) (hsmall : o.hi < 2^200)
    (ha : o.lo ≤ N) (hb : N < 4002000000000000000) :
    Real.log (N : ℝ) ≤ (N : ℝ)/(o.lo : ℝ)*(o.sharpLogHi : ℝ) := by
  have h4 : (4 : ℝ) ≤ o.lo := by exact_mod_cast (show 4 ≤ o.lo by have := ho.lo_min; omega)
  have hlo : (0 : ℝ) < o.lo := by linarith
  have hle : (o.lo : ℝ) ≤ N := by exact_mod_cast ha
  have hhi : Real.log (o.lo : ℝ) ≤ (o.sharpLogHi : ℝ) :=
    OnePlusTwoGRH.sharpLogN_le ho hsmall le_rfl ho.interval
  have hone : 1 ≤ Real.log (o.lo : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at hh
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ) < 4) h4)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have ht := Real.log_le_sub_one_of_pos (div_pos (hlo.trans_le hle) hlo)
  rw [Real.log_div (hlo.trans_le hle).ne' hlo.ne'] at ht
  have hr : 1 ≤ (N : ℝ)/(o.lo : ℝ) := (one_le_div hlo).mpr hle
  have hx := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr (hone.trans hhi))
  nlinarith only [hx, ht, hhi]

theorem v_up_to_normalizer {N : ℕ} (ho : o.Valid) (hA : o.lo ≤ N) {x r c : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) :
    Real.sqrt (N:ℝ)*x + (r+(N:ℝ)/(o.lo:ℝ)*c) ≤
      ((N:ℝ)/6) * ((6/(o.lo.sqrt:ℝ))*x+(6/(o.lo:ℝ))*(r+c)) := by
  rw [← add_assoc]
  refine (add_le_add (up_to_normalizer_general ho hA hx hr) (le_refl ((N:ℝ)/(o.lo:ℝ)*c))).trans_eq ?_
  ring

private theorem sharpInvFourth {N : ℕ} (ho : o.Valid) (hA : o.lo ≤ N) :
    (N : ℝ)^(-(1/4 : ℝ)) ≤ (o.fourth : ℝ)⁻¹ := by
  have hR : 0 < (o.fourth : ℝ) := by exact_mod_cast fourth_pos ho
  have hh : o.fourth^2 ≤ o.lo.sqrt := by simpa [OrdinaryParams.fourth,pow_two] using Nat.sqrt_le o.lo.sqrt
  have hn : o.fourth^4 ≤ N := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
    exact ((Nat.pow_le_pow_left hh 2).trans (by simpa [pow_two] using Nat.sqrt_le o.lo)).trans hA
  have hnR : (o.fourth : ℝ)^(4 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ (o.fourth : ℝ)^(4 : ℕ) by positivity) hnR
    (by norm_num : (0 : ℝ) ≤ 1/4)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le,
    show ((4 : ℕ) : ℝ)*(1/4) = 1 by norm_num, Real.rpow_one] at h
  rw [Real.rpow_neg (Nat.cast_nonneg N)]
  exact inv_anti₀ hR h

private theorem quadError_sharp {N d : ℕ} [NeZero d] (ho : o.Valid) (hA : o.lo ≤ N)
    (hlevel : Real.log (d : ℝ) ≤ (sharpLog o.conductorCap : ℝ)) (χ : DirichletCharacter ℂ d) :
    quadError (N : ℝ) χ ≤
      Real.sqrt (N : ℝ) * ((if χ = 1 then spectralConstant + 1/16 else 0) +
        (50/193 : ℝ)*Real.log (χ.conductor : ℝ) - 1/16) +
      if χ = 1 then (o.zetaRemainder : ℝ) else (o.nonprincipalRemainder : ℝ) := by
  have hr := sharpInvFourth ho hA
  by_cases hχ : χ = 1
  · subst χ
    simp only [quadError, ite_true, DirichletCharacter.conductor_one, Nat.cast_one, Real.log_one,
      mul_zero, add_zero, add_sub_cancel_right, OrdinaryParams.zetaRemainder, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    rw [div_eq_mul_inv (70 : ℝ)]
    norm_num only [spectralConstant]
    nlinarith only [mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 70)]
  · have hc : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hlog := (Real.log_le_log (show (0 : ℝ) < χ.conductor by exact_mod_cast hc)
      (show (χ.conductor : ℝ) ≤ d by exact_mod_cast Nat.le_of_dvd (NeZero.pos d) χ.conductor_dvd_level)).trans hlevel
    have hc0 := Real.log_nonneg (show (1 : ℝ) ≤ χ.conductor by exact_mod_cast hc)
    have hu := mul_le_mul (add_le_add_right hlog 70) hr (Real.rpow_nonneg (Nat.cast_nonneg N) _)
      (by linarith : 0 ≤ 70+(sharpLog o.conductorCap : ℝ))
    simp only [quadError, hχ, ite_false, zero_add, OrdinaryParams.nonprincipalRemainder, Rat.cast_add,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    rw [div_eq_mul_inv (70 + (sharpLog o.conductorCap : ℝ))]
    nlinarith only [hu]

theorem expandedPsi_error_sharp {N d K C : ℕ} [NeZero d] (hGRH : GRH) (hK : K ≠ 0)
    (ho : o.Valid) (hsmall : o.hi < 2^200) (hA : o.lo ≤ N) (hB : N < 4002000000000000000) (hlevel : d ≤ o.conductorCap)
    (hc : (K.primeFactors ∪ d.primeFactors).card ≤ C) (a : DirichletCharacter ℂ d → ℂ) :
    ‖expandedPsi (N : ℝ) K a - a 1 * ((N : ℝ)/6 : ℂ)‖ ≤
      Real.sqrt (N : ℝ)*((spectralConstant+1/16)*‖a 1‖ + (50/193 : ℝ)*coeffMoment a - coeffMass a/16) +
      coeffMass a*((o.nonprincipalRemainder : ℝ)+((N : ℝ)/(o.lo : ℝ)*(o.sharpLogHi : ℝ))*C/4) +
      ‖a 1‖*((o.zetaRemainder : ℝ)-(o.nonprincipalRemainder : ℝ)) := by
  have hN : 1 ≤ N := by have := ho.lo_min; omega
  have hlog := Ideal.sharpLogN_le ho hsmall hA hB
  have hl0 := (Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN)).trans hlog
  have hchain : (1/4 : ℝ)*Real.log (N : ℝ)*((K.primeFactors ∪ d.primeFactors).card : ℝ) ≤
      ((N : ℝ)/(o.lo : ℝ)*(o.sharpLogHi : ℝ))*C/4 := by
    have hcR : ((K.primeFactors ∪ d.primeFactors).card : ℝ) ≤ (C : ℝ) := by exact_mod_cast hc
    have hm := mul_le_mul hlog hcR (Nat.cast_nonneg _) hl0
    linarith only [hm]
  have hsum (v : ℝ) : (∑ χ : DirichletCharacter ℂ d, ‖a χ‖*(if χ = 1 then v else 0)) = ‖a 1‖*v := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro χ _ hχ
      simp [hχ]
    · simp
  let nr : ℝ := o.nonprincipalRemainder
  let zr : ℝ := o.zetaRemainder
  calc
    _ ≤ ∑ χ, ‖a χ‖*(quadError (N : ℝ) χ +
        1/4*Real.log (N : ℝ)*((K.primeFactors ∪ d.primeFactors).card : ℝ)) :=
      expandedPsi_error hGRH hK (by exact_mod_cast hN) a
    _ ≤ ∑ χ, ‖a χ‖*(Real.sqrt (N : ℝ)*((if χ=1 then spectralConstant+1/16 else 0)+
        (50/193 : ℝ)*Real.log (χ.conductor : ℝ)-1/16) +
        (if χ=1 then zr else nr)+((N : ℝ)/(o.lo : ℝ)*(o.sharpLogHi : ℝ))*C/4) := by
      apply Finset.sum_le_sum
      intro χ _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [nr,zr] using add_le_add (quadError_sharp ho hA (sharpLogLevel_sound ho hlevel) χ) hchain
    _ = _ := by
      have he (χ : DirichletCharacter ℂ d) :
          ‖a χ‖*(Real.sqrt (N : ℝ)*((if χ=1 then spectralConstant+1/16 else 0)+
             (50/193 : ℝ)*Real.log (χ.conductor : ℝ)-1/16) +
             (if χ=1 then zr else nr)+((N : ℝ)/(o.lo : ℝ)*(o.sharpLogHi : ℝ))*C/4) =
          Real.sqrt (N : ℝ)*(‖a χ‖*(if χ=1 then spectralConstant+1/16 else 0)) +
          (Real.sqrt (N : ℝ)*(50/193))*(‖a χ‖*Real.log (χ.conductor : ℝ)) +
          ‖a χ‖*(nr+((N : ℝ)/(o.lo : ℝ)*(o.sharpLogHi : ℝ))*C/4-Real.sqrt (N : ℝ)/16) +
          ‖a χ‖*(if χ=1 then zr-nr else 0) := by
        by_cases hh : χ=1 <;> simp only [hh, ite_true, ite_false] <;> ring
      rw [Finset.sum_congr rfl (fun χ _ => he χ), Finset.sum_add_distrib, hsum, Finset.sum_add_distrib,
        Finset.sum_add_distrib, ← Finset.mul_sum, hsum, ← Finset.mul_sum, ← coeffMoment,
        ← Finset.sum_mul, ← coeffMass]
      dsimp [nr,zr]
      ring

/-- Normalize the sharp estimate after combining the moment and the signed spectral offset
at the actual coefficient mass. -/
theorem sharpCoeffError {N d K C depth : ℕ} [NeZero d] (hGRH : GRH) (hK : K ≠ 0)
    (ho : o.Valid) (hsmall : o.hi < 2^200) (hA : o.lo ≤ N) (hB : N < 4002000000000000000) (hlevel : d ≤ o.conductorCap)
    (hc : (K.primeFactors ∪ d.primeFactors).card ≤ C) (a : DirichletCharacter ℂ d → ℂ)
    {V m : ℝ} {pole g : ℚ} (hV : 0 < V) (hp : 0 ≤ (pole : ℝ)) (hml : m ≤ (2 : ℝ)^depth)
    (ha : a 1 = ((V*(pole : ℝ) : ℝ) : ℂ)) (hm : coeffMass a = V*m)
    (hg : coeffMoment a ≤ V*m*(g : ℝ)) :
    ‖expandedPsi (N : ℝ) K a - a 1 * ((N : ℝ)/6 : ℂ)‖ ≤
      V * ((N : ℝ)/6) * (o.sharpError depth pole g C : ℝ) := by
  have hbase := Ideal.expandedPsi_error_sharp hGRH hK ho hsmall hA hB hlevel hc a
  have hnorm : ‖a 1‖ = V*(pole : ℝ) := by
    rw [ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hV.le hp)]
  have hpM : (pole : ℝ) ≤ (2 : ℝ)^depth := by
    have hs : ‖a 1‖ ≤ coeffMass a :=
      Finset.single_le_sum (f := fun χ => ‖a χ‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ 1)
    rw [hnorm,hm] at hs
    exact (le_of_mul_le_mul_left hs hV).trans hml
  have hM : 0 ≤ V*m := by
    rw [← hm]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hlog : 0 ≤ (o.sharpLogHi : ℝ) :=
    sharpLog_nonneg (by have := ho.lo_min; have := ho.interval; omega) hsmall
  have hdlog : 0 ≤ (sharpLog o.conductorCap : ℝ) :=
    sharpLog_nonneg ((NeZero.pos d).trans_le hlevel) (ho.level.trans_lt (by decide))
  have hnr : 0 ≤ (o.nonprincipalRemainder : ℝ) := by
    unfold OrdinaryParams.nonprincipalRemainder
    push_cast
    positivity
  have hzr : 0 ≤ (o.zetaRemainder : ℝ) := by
    unfold OrdinaryParams.zetaRemainder
    push_cast
    positivity
  let n := (2 : ℝ)^depth
  let b := max (0 : ℝ) ((50/193 : ℝ)*(g : ℝ)-1/16)
  let z := (o.zetaRemainder : ℝ)
  let r := (o.nonprincipalRemainder : ℝ)
  let ch : ℝ := (o.sharpLogHi : ℝ)*C/4
  let sp := (spectralConstant+1/16)*(pole : ℝ) + n*b
  let rest := n*r+(pole : ℝ)*(z-r)
  have hb0 : 0 ≤ b := le_max_left _ _
  have hb : (50/193 : ℝ)*(g : ℝ)-1/16 ≤ b := le_max_right _ _
  have hsp : 0 ≤ sp := by
    have hh : (0 : ℝ) ≤ spectralConstant+1/16 := by norm_num [spectralConstant]
    exact add_nonneg (mul_nonneg hh hp) (mul_nonneg (by positivity : 0 ≤ n) hb0)
  have hch : 0 ≤ ch := by dsimp [ch]; positivity
  have hrest : 0 ≤ rest := by
    have hsub : 0 ≤ n - (pole : ℝ) := sub_nonneg.mpr hpM
    have hf : rest = (n-(pole : ℝ))*r + (pole : ℝ)*z := by dsimp [rest]; ring
    rw [hf]
    exact add_nonneg (mul_nonneg hsub hnr) (mul_nonneg hp hzr)
  have hsp2 : (spectralConstant+1/16)*(V*(pole : ℝ)) + (50/193 : ℝ)*coeffMoment a - V*m/16 ≤ V*sp := by
    have hx := mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 50/193)
    have hy := mul_le_mul_of_nonneg_left hb hM
    have hz := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hml hV.le) hb0
    dsimp [sp,n] at ⊢ hz
    nlinarith only [hx,hy,hz]

  let ratio := (N:ℝ)/(o.lo:ℝ)
  have htail : V*m*(r+ratio*ch) + V*(pole : ℝ)*(z-r) ≤ V*(rest + ratio*(n*ch)) := by
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hml hV.le)
      (add_nonneg (show 0 ≤ r from hnr) (mul_nonneg (show 0 ≤ ratio by dsimp [ratio]; positivity) hch))
    refine (add_le_add ht (le_refl (V*(pole : ℝ)*(z-r)))).trans_eq ?_
    dsimp only [rest,n]
    ring
  rw [hnorm,hm] at hbase
  have hs := mul_le_mul_of_nonneg_left hsp2 (Real.sqrt_nonneg (N : ℝ))
  have htemp : ‖expandedPsi (N : ℝ) K a - a 1 * ((N : ℝ)/6 : ℂ)‖ ≤
      V * (Real.sqrt (N : ℝ)*sp+(rest+ratio*(n*ch))) := by
    dsimp only [z,r,ch,ratio] at htail ⊢
    nlinarith only [hbase,hs,htail]
  refine htemp.trans (le_trans (mul_le_mul_of_nonneg_left
    (v_up_to_normalizer (c := n*ch) ho hA hsp hrest) hV.le) ?_)
  rw [sharpError_cast]
  dsimp only [sp,n,rest,r,z,ch,b]
  exact le_of_eq (by ring)

end Ideal
