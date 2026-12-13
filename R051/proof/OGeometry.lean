import OSet
import OnePlusTwoGRH.Blocks.Pricing

/- The majorant on odd quotients replaces the pointwise weight cap.
   The last statement adapts Blocks.Pricing.geom_point at 386c0473. -/
namespace Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Blocks

theorem geometry_charge_at_r51 {o : OrdinaryParams} {N q : ℕ} (ho : o.Valid)
    (hA : o.lo ≤ N) (hEven : Even N) (hq : 0 < q)
    {L : ℝ} (hlog : Real.log (N : ℝ) ≤ L) (hlog0 : 0 ≤ L) :
    chargeWeight N o.z (q ^ 2) / 2 ≤ normalizer N o.z *
      (L / (4 * (fullVolumeQ o.head : ℝ)) * (1 / (q : ℝ)^2 + 2 / (N : ℝ))) := by
  have hN : 0 < N := by have := ho.lo_min; omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hV := fullVolumeQ_pos o.head (fun r hr => (o.head_prime r hr).2)
  have hvol := fullVolumeQ_le_head N o.head (fun r hr => (o.head_prime r hr).2)
  rw [OrdinaryParams.head_volume] at hvol
  have hnorm : (N : ℝ) / 6 * (fullVolumeQ o.head : ℝ) ≤ normalizer N o.z :=
    mul_le_mul_of_nonneg_left hvol (by positivity)
  calc
    _ ≤ (Real.log (N : ℝ) / 12 * ((N : ℝ)/(q : ℝ)^2 + 2)) / 2 :=
      div_le_div_of_nonneg_right (chargeWeight_odd_r51 hN ho.z_min hEven hq) (by norm_num)
    _ ≤ (L / 12 * ((N : ℝ)/(q : ℝ)^2 + 2)) / 2 := by
      gcongr
    _ = (N : ℝ) / 6 * (fullVolumeQ o.head : ℝ) *
        (L / (4 * (fullVolumeQ o.head : ℝ)) * (1 / (q : ℝ)^2 + 2 / (N : ℝ))) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (by positivity)

theorem geometry_charge_compat_r51 {o : OrdinaryParams} {N q : ℕ} (ho : o.Valid)
    (hA : o.lo ≤ N) (hEven : Even N) (hq : 0 < q)
    {L : ℝ} (hscale : 2 * Real.log (N : ℝ) ≤ 3 * L) (hlog0 : 0 ≤ L) :
    chargeWeight N o.z (q ^ 2) / 2 ≤ normalizer N o.z *
      (3*L/(8*(fullVolumeQ o.head : ℝ)) * (1/(q : ℝ)^2 + 2/(o.lo : ℝ))) := by
  have hApos : 0 < (o.lo : ℝ) := by exact_mod_cast (show 0 < o.lo by have := ho.lo_min; omega)
  have hN : 0 < N := by have := ho.lo_min; omega
  have hV := fullVolumeQ_pos o.head (fun r hr => (o.head_prime r hr).2)
  have h := geometry_charge_at_r51 ho hA hEven hq
    (show Real.log (N : ℝ) ≤ 3*L/2 by linarith) (by positivity)
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (normalizer_pos hN).le
  rw [show (3 * L / 2) / (4 * (fullVolumeQ o.head : ℝ)) =
        3 * L / (8 * (fullVolumeQ o.head : ℝ)) by field_simp <;> ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hApos (by exact_mod_cast hA))

theorem geom_point {o : OrdinaryParams} {N q a b : ℕ} (ho : o.Valid) (hsmall : o.hi < 2^200)
    (hA : o.lo ≤ N) (hB : N < 4002000000000000000) (hcube : N^2 ≤ o.lo^3) (he : Even N) (ha : 0 < a) (hl : a ≤ q) (hr : q ≤ b)
    (hs : 0 ≤ o.geomValues.2) :
    chargeWeight N o.z (q^2)/2 ≤ normalizer N o.z * ((geomLine o a b).atPoint a q : ℝ) := by
  have hL : (0 : ℝ) ≤ o.sharpLogHi :=
    sharpLog_nonneg (by have := ho.lo_min; have := ho.interval; omega) hsmall
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by have := ho.lo_min; omega)
  have hi : 0 < o.hi := by have := ho.lo_min; have := ho.interval; omega
  have hc : (N : ℝ)^2 ≤ (o.hi : ℝ)^3 := by
    exact_mod_cast hcube.trans (Nat.pow_le_pow_left ho.interval.le 3)
  have hx := Real.log_le_log (pow_pos hn 2) hc
  rw [Real.log_pow, Real.log_pow] at hx
  have hscl : 2 * Real.log (N : ℝ) ≤ 3 * (o.sharpLogHi : ℝ) := by
    have hu : Real.log (o.hi : ℝ) ≤ (o.sharpLogHi : ℝ) := sharpLog_sound hi hsmall
    norm_num at hx
    linarith
  have hm := geometry_charge_compat_r51 ho hA he (ha.trans_le hl) hscl hL
  have hp : chargeWeight N o.z (q^2)/2 ≤ normalizer N o.z * (o.sharpGeometryFee q : ℝ) := by
    simpa only [OrdinaryParams.sharpGeometryFee,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_add,Rat.cast_ofNat,Rat.cast_one] using hm
  refine hp.trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr ?_)
    (normalizer_pos (Z := o.z) (by have := ho.lo_min; omega : 0 < N)).le)
  have qa : (0 : ℚ) < a := by exact_mod_cast ha
  have lq : (a : ℚ) ≤ q := by exact_mod_cast hl
  have rq : (q : ℚ) ≤ b := by exact_mod_cast hr
  have hch := mul_le_mul_of_nonneg_left (twoPole_point qa qa lq rq) hs
  have hid : o.sharpGeometryFee q = o.geomValues.1+o.geomValues.2*(1/(q : ℚ)^2) := by
    unfold OrdinaryParams.sharpGeometryFee OrdinaryParams.geomValues
    ring
  rw [hid,geomLine,linearPrice_point]
  simp only [zero_mul,add_zero]
  simpa only [sub_zero,pow_two] using add_le_add (le_refl o.geomValues.1) hch

end Ideal


