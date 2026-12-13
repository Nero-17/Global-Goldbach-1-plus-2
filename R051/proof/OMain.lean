import OnePlusTwoGRH.GeneralOrdinaryMain
import OnePlusTwoGRH.SharpOrdinaryData

import OSpectral

namespace Ideal
open OnePlusTwoGRH

open scoped BigOperators Classical
open OnePlusTwoGRH.Release.StandaloneVM

variable {o : OrdinaryParams}

private theorem sharpHeadVM_error {N : ℕ} (hGRH : GRH) (ho : o.Valid) (hsmall : o.hi < 2^200) (hA : o.lo ≤ N) (hB : N < 4002000000000000000) :
    |generalHeadVM o N - normalizer N o.z| ≤ normalizer N o.z *
      (o.sharpError o.head.length 1 (sharpMeanHeadLog o.head) (o.head.length + 1) : ℝ) := by
  haveI : NeZero o.head.prod := ⟨generalHead_nonzero o⟩
  obtain ⟨a, haeval, ha1, hmass, hmoment⟩ := head_coefficients N o.head o.head_prime o.head_coprime
  have hV := headVolume_pos N o.head (fun q hq => (o.head_prime q hq).2)
  have hqpos (q : ℕ) (hq : q ∈ o.head) : 0 < q ∧ q < 2^200 :=
    ⟨(o.head_prime q hq).1.pos,(OrdinaryParams.mem_head.mp hq).1.trans_le (ho.zy.trans (ordinary_y_small ho).le)⟩
  have hmp : (headMultiplicity N o.head : ℝ) ≤ (2 : ℝ) ^ o.head.length := by
    exact_mod_cast headMultiplicity_le N o.head
  have hmoment' : coeffMoment a ≤ headVolume N o.head * headMultiplicity N o.head * (sharpMeanHeadLog o.head : ℝ) := by
    rw [hmoment]
    exact mul_le_mul_of_nonneg_left (sharpHeadLog_le N o.head hqpos) (by positivity)
  have hlevel : o.head.prod ≤ o.conductorCap := by
    have hy : 0 < o.y := by have := ho.zy; have := ho.z_min; omega
    exact Nat.le_mul_of_pos_right _ (pow_pos hy 2)
  have hc : ((2 : ℕ).primeFactors ∪ o.head.prod.primeFactors).card ≤ o.head.length + 1 := by
    have h := generalPrefix_chain o o.head.length
    simpa only [List.take_length] using h
  have herr := Ideal.sharpCoeffError (K := 2) (C := o.head.length + 1) (depth := o.head.length)
    (pole := 1) (g := sharpMeanHeadLog o.head) hGRH (by decide) ho hsmall hA hB hlevel hc a
    hV (by positivity) hmp (by simpa only [Rat.cast_one,mul_one] using ha1) hmass hmoment'
  have hcast : expandedPsi (N : ℝ) 2 a = (generalHeadVM o N : ℂ) := by
    unfold generalHeadVM
    refine expandedPsi_eq_filteredVM a (fun n => n.Coprime o.head.prod ∧ headPass o.head N n) ?_
    intro n _ _
    by_cases hc : n.Coprime o.head.prod
    · have heq : headIndicator N n o.head = if headPass o.head N n then 1 else 0 :=
        headIndicator_pass o.head N n
      rw [haeval n hc, heq]
      split_ifs <;> first | rfl | (exfalso; tauto)
    · rw [evaluateCoeffs_nonunit a hc]
      split_ifs <;> first | rfl | (exfalso; tauto)
  have hnorm : a 1 * ((N : ℝ) / 6 : ℂ) = (normalizer N o.z : ℂ) := by
    rw [ha1, OrdinaryParams.head_volume, normalizer]
    push_cast
    ring
  rw [hcast, hnorm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at herr
  simpa only [OrdinaryParams.head_volume, normalizer, mul_comm ((N : ℝ) / 6)] using herr

private theorem scale_discard {N : ℕ} (ho : o.Valid) (hsmall : o.hi < 2^200)
    (hA : o.lo ≤ N) :
    (Real.sqrt (N : ℝ) + 1 + (o.z : ℝ) + 1) * Real.log (N : ℝ) / 4 ≤
      ((o.sharpLogHi : ℝ) * o.discard / 4) * (N : ℝ) / o.lo := by
  have ha : 16 ≤ (o.lo : ℝ) := by
    exact_mod_cast (show 16 ≤ o.lo by have := ho.lo_min; omega)
  have ha' : (0 : ℝ) < o.lo := by linarith
  have hab : (o.lo : ℝ) ≤ N := by exact_mod_cast hA
  have hb : (0 : ℝ) < N := ha'.trans_le hab
  have hmin : 2 ≤ Real.log (o.lo : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2^4)
      (show (2 : ℝ)^4 ≤ (o.lo : ℝ) by rw [show (2 : ℝ)^4 = 16 by norm_num]; exact ha)
    rw [Real.log_pow] at h
    norm_num at h
    have htwo := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at htwo
    linarith only [h, htwo]
  have hup : Real.log (o.lo : ℝ) ≤ (o.sharpLogHi : ℝ) :=
    OnePlusTwoGRH.sharpLogN_le ho hsmall le_rfl ho.interval
  let x := Real.sqrt (N : ℝ)
  let y := Real.sqrt (o.lo : ℝ)
  have hx : 0 < x := Real.sqrt_pos.2 hb
  have hy : 0 < y := Real.sqrt_pos.2 ha'
  have hxy : y ≤ x := Real.sqrt_le_sqrt hab
  have hxx : x^2 = (N : ℝ) := Real.sq_sqrt hb.le
  have hyy : y^2 = (o.lo : ℝ) := Real.sq_sqrt ha'.le
  have logxy : y * Real.log (N : ℝ) ≤ x * (o.sharpLogHi : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at h
    have hmul := mul_le_mul_of_nonneg_right h hy.le
    rw [sub_mul (x / y), div_mul_cancel₀ _ hy.ne'] at hmul
    have h1 : Real.log (N : ℝ) = 2 * Real.log x := by
      rw [← hxx, Real.log_pow]
      norm_num
    have h2 : Real.log (o.lo : ℝ) = 2 * Real.log y := by
      rw [← hyy, Real.log_pow]
      norm_num
    have h3 := mul_le_mul_of_nonneg_right hmin (sub_nonneg.mpr hxy)
    have h4 := mul_le_mul_of_nonneg_left hup hx.le
    rw [h2] at h3 h4
    rw [h1]
    linarith only [hmul, h3, h4]
  have hyb : y ≤ (o.hi.sqrt : ℝ) + 1 := by
    have hlt : o.hi < (o.hi.sqrt+1)^2 := by
      simpa only [pow_two] using Nat.lt_succ_sqrt o.hi
    have hnat := ho.interval.le.trans hlt.le
    have hr : (o.lo : ℝ) ≤ ((o.hi.sqrt : ℝ) + 1)^2 := by exact_mod_cast hnat
    have hh := Real.sqrt_le_sqrt hr
    rw [Real.sqrt_sq (by positivity)] at hh
    exact hh
  have hD : y * (x + 1 + (o.z : ℝ) + 1) ≤ x * (o.discard : ℝ) := by
    unfold OrdinaryParams.discard
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hyb hx.le,
      mul_le_mul_of_nonneg_right hxy (show (0 : ℝ) ≤ (o.z : ℝ) + 2 by positivity)]
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by linarith)
  have h := mul_le_mul hD logxy (mul_nonneg hy.le hlog)
    (mul_nonneg hx.le (Nat.cast_nonneg _))
  apply (le_div_iff₀ ha').mpr
  change (x + 1 + (o.z : ℝ) + 1) * Real.log (N : ℝ) / 4 * (o.lo : ℝ) ≤ _
  rw [← hyy]
  calc
    _ = y * (x + 1 + (o.z : ℝ) + 1) * (y * Real.log (N : ℝ)) / 4 := by ring
    _ ≤ x * (o.discard : ℝ) * (x * (o.sharpLogHi : ℝ)) / 4 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = (o.sharpLogHi : ℝ) * o.discard / 4 * (N : ℝ) := by rw [← hxx]; ring

theorem ordinary_S_sharp {N : ℕ} (hGRH : GRH) (ho : o.Valid) (hsmall : o.hi < 2^200) (hA : o.lo ≤ N) (hB : N < 4002000000000000000) (hEven : Even N) :
    normalizer N o.z * (o.sharpMainLo : ℝ) ≤ S N o.z := by
  have herr := sharpHeadVM_error hGRH ho hsmall hA hB
  have hN2 : 2 ≤ N := by have := ho.lo_min; omega
  have hv : generalHeadVM o N ≤ S N o.z +
      ((o.sharpLogHi : ℝ) * o.discard / 4) * (N : ℝ) / o.lo := by
    have h1 := generalHeadVM_le_sieved o N hEven
    have h2 := general_sievedVm_le_sievedPrimes o N hN2
    have h3 := general_sievedPrimes_le_S o N
    have h4 := scale_discard ho hsmall hA
    linarith only [h1, h2, h3, h4]
  have hl := (abs_le.mp herr).1
  have hVmin := fullVolumeQ_pos o.head (fun q hq => (o.head_prime q hq).2)
  have hV := fullVolumeQ_le_head N o.head (fun q hq => (o.head_prime q hq).2)
  rw [OrdinaryParams.head_volume] at hV
  have hApos : 0 < (o.lo : ℝ) := by exact_mod_cast (show 0 < o.lo by have := ho.lo_min; omega)
  have hlog0 : (0 : ℝ) ≤ o.sharpLogHi := sharpLog_nonneg (by have := ho.lo_min; have := ho.interval; omega) hsmall
  have hdisc : ((o.sharpLogHi : ℝ) * o.discard / 4) * (N : ℝ) / o.lo ≤ normalizer N o.z *
      ((6 / o.lo : ℝ) * (o.sharpLogHi : ℝ) * o.discard / (4 * (fullVolumeQ o.head : ℝ))) := by
    let t : ℝ := (o.sharpLogHi : ℝ) * o.discard / 4
    have ht : 0 ≤ t := by dsimp [t]; positivity
    calc
      _ = (t / ((o.lo : ℝ) * (fullVolumeQ o.head : ℝ))) *
          ((N : ℝ) * (fullVolumeQ o.head : ℝ)) :=
        by dsimp [t]; field_simp [hApos.ne', hVmin.ne'] <;> ring
      _ ≤ (t / ((o.lo : ℝ) * (fullVolumeQ o.head : ℝ))) * ((N : ℝ) * volume N o.z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (Nat.cast_nonneg N))
          (div_nonneg ht (mul_nonneg hApos.le hVmin.le))
      _ = _ := by
        unfold normalizer
        dsimp [t]
        field_simp [hApos.ne', hVmin.ne'] <;> ring
  have hf : normalizer N o.z * (1 - (o.sharpError o.head.length 1 (sharpMeanHeadLog o.head)
    (o.head.length + 1) : ℝ) - (6 / o.lo : ℝ) * (o.sharpLogHi : ℝ) * o.discard /
      (4 * (fullVolumeQ o.head : ℝ))) ≤ S N o.z := by
    nlinarith only [hl, hv, hdisc]
  have hcast : (o.sharpMainLo : ℝ) =
      1 - (o.sharpError o.head.length 1 (sharpMeanHeadLog o.head) (o.head.length + 1) : ℝ) -
        (6 / o.lo : ℝ) * (o.sharpLogHi : ℝ) * o.discard / (4 * (fullVolumeQ o.head : ℝ)) := by
    unfold OrdinaryParams.sharpMainLo
    push_cast
    rfl
  rw [hcast]
  exact hf

end Ideal

