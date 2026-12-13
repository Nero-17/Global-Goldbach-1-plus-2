import OSpectral
import OnePlusTwoGRH.Hybrid.QuadraticCharge

/- Adapted from Hybrid/SpectralPrice and Hybrid/QuadraticCharge, Change of Basis
   Project at 386c0473. The original catalogue is retained. The chain error
   is normalized before the upper endpoint is removed. -/
namespace Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Hybrid
open scoped BigOperators Classical

theorem expanded_re_le {o : OrdinaryParams} {N d K C : ℕ} [NeZero d] (grh : GRH) (hK : K ≠ 0)
    (ho : o.Valid) (small : o.hi < 2^200) (ha : o.lo ≤ N) (hb : N < 4002000000000000000)
    (level : d ≤ o.conductorCap) (chains : (K.primeFactors ∪ d.primeFactors).card ≤ C)
    (a : DirichletCharacter ℂ d → ℂ) {h m j : ℚ} (principal : a 1 = (h : ℂ)) (h0 : 0 ≤ h)
    (mass : coeffMass a = (m : ℝ)) (moment : coeffMoment a ≤ (j : ℝ))
    (hsp : 0 ≤ spectralPart h m j) :
    (expandedPsi (N : ℝ) K a).re ≤ (N : ℝ)/6 * (rawPrice o C h m j : ℝ) := by
  have hr : (0 : ℝ) ≤ h := by exact_mod_cast h0
  have hnorm : ‖a 1‖ = (h : ℝ) := by
    rw [principal, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hm0 : 0 ≤ coeffMass a := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hm := Finset.single_le_sum (s := Finset.univ) (f := fun χ => ‖a χ‖)
    (fun χ _ => norm_nonneg _) (Finset.mem_univ 1)
  change ‖a 1‖ ≤ coeffMass a at hm
  rw [hnorm,mass] at hm
  have logc := sharpLog_nonneg ((NeZero.pos d).trans_le level) (ho.level.trans_lt (by decide))
  have npos : 0 ≤ (o.nonprincipalRemainder : ℝ) := by
    unfold OrdinaryParams.nonprincipalRemainder
    push_cast
    positivity
  have zpos : 0 ≤ (o.zetaRemainder : ℝ) := by
    unfold OrdinaryParams.zetaRemainder
    push_cast
    positivity
  have res0 : 0 ≤ ((m : ℝ)-h)*o.nonprincipalRemainder+(h : ℝ)*o.zetaRemainder :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hm) npos) (mul_nonneg hr zpos)
  have sp0 : 0 ≤ (spectralPart h m j : ℝ) := by exact_mod_cast hsp
  have herr := Ideal.expandedPsi_error_sharp grh hK ho small ha hb level chains a
  rw [hnorm,mass] at herr
  have hs : (spectralConstant + 1/16)*(h : ℝ) + 50/193*coeffMoment a - (m : ℝ)/16 ≤
      (spectralPart h m j : ℝ) := by
    simp only [spectralPart, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat, spectralConstantQ, spectralConstant]
    linarith only [moment]
  have hraw := Ideal.v_up_to_normalizer
    (c := (m : ℝ)*(o.sharpLogHi : ℝ)*C/4) ho ha sp0 res0
  have tmp := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (N : ℝ))
  have he : (expandedPsi (N : ℝ) K a - a 1 * ((N : ℝ)/6 : ℂ)).re ≤
      ((N : ℝ)/6) * ((6/(o.lo.sqrt : ℝ))*(spectralPart h m j : ℝ) +
      (6/(o.lo : ℝ))*((((m : ℝ)-h)*o.nonprincipalRemainder+(h : ℝ)*o.zetaRemainder) +
      (m : ℝ)*(o.sharpLogHi : ℝ)*C/4)) := by
    refine (Complex.re_le_norm _).trans (herr.trans (le_trans ?_ hraw))
    refine le_trans ?_ (add_le_add tmp (le_refl _))
    exact le_of_eq (by ring)
  have ec : a 1 * ((N : ℝ)/6 : ℂ) = (((h : ℝ)*((N : ℝ)/6) : ℝ) : ℂ) := by
    rw [principal]
    push_cast <;> rfl
  rw [Complex.sub_re,ec,Complex.ofReal_re] at he
  apply (sub_le_iff_le_add.mp he).trans_eq
  simp only [residualPart, Rat.cast_sub, rawPrice,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
  ring

private theorem degree_bound (o : OrdinaryParams) {q e t : ℕ}
    (ho : o.Valid) (hy : q < o.y) (he2 : e ≤ 2) :
    (o.head.take t).prod*q^e ≤ o.conductorCap := by
  have hY : 0 < o.y := by have := ho.z_min; have := ho.zy; omega
  exact Nat.mul_le_mul (generalPrefix_prod_le o t) ((Nat.pow_le_pow_left hy.le e).trans (Nat.pow_le_pow_right hY he2))

private theorem chain_bound (o : OrdinaryParams) {q e t : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    ((2 : ℕ).primeFactors ∪ ((o.head.take t).prod*q^e).primeFactors).card ≤ t+2 := by
  rw [Nat.primeFactors_mul (generalPrefix_nonzero o t) (pow_ne_zero _ hq.ne_zero),
    Nat.primeFactors_prime_pow (by omega : e ≠ 0) hq, ← Finset.union_assoc]
  have hh := Finset.card_union_le ((2 : ℕ).primeFactors ∪ (o.head.take t).prod.primeFactors) {q}
  have hlen : (o.head.take t).length ≤ t := by simp [List.length_take]
  simp only [Finset.card_singleton] at hh
  have := generalPrefix_chain o t
  omega

theorem quadratic_charge_cap {o : OrdinaryParams} {N q e k t b : ℕ} (logCap : ℚ)
    (hlog : Real.log (q : ℝ) ≤ (logCap : ℝ)) (grh : GRH) (ho : o.Valid)
    (small : o.hi < 2^200) (ha : o.lo ≤ N) (hb : N < 4002000000000000000)
    (hq : q.Prime) (hz : o.z ≤ q) (hy : q < o.y) (he : 1 ≤ e) (he2 : e ≤ 2)
    (design : CheckedDesign o k t b) :
    chargeWeight N o.z (q^e)/2 ≤ normalizer N o.z * (designFee o k t b q e logCap : ℝ) := by
  let ps := o.head.take t
  let level := ps.prod*q^e
  let s := apStats (designStats o k t b) q e logCap
  let price := rawPrice o (t+2) s.principal s.mass s.moment
  have hsp := design.spectral (ho.z_min.trans hz) hq he hlog
  have pole := qPole_range (e := e) hq
  have ph : 0 ≤ s.principal := mul_nonneg design.principal pole.1
  have pm : s.principal ≤ s.mass := (mul_le_of_le_one_right design.principal pole.2).trans design.mass
  have hprice : 0 ≤ price := rawPrice_nonneg ho small ph pm hsp
  have V := fullVolumeQ_pos o.head (fun p hp => (o.head_prime p hp).2)
  have eqFee : (designFee o k t b q e logCap : ℝ) = (price : ℝ)/(2*(fullVolumeQ o.head : ℝ)) := by
    exact_mod_cast (rawPrice_eq_fee (k := k) (t := t) (b := b) (q := q) (e := e) o logCap).symm
  have qpos := normalizer_pos (Z := o.z) ((by have := ho.lo_min; omega : 0 < o.lo).trans_le ha)
  by_cases active : q ∣ N
  · rw [chargeWeight_zero_of_dvd hq (dvd_pow_self q (by omega : e ≠ 0)) active, zero_div, eqFee]
    exact mul_nonneg qpos.le (div_nonneg (by exact_mod_cast hprice) (by positivity))
  haveI : NeZero level := ⟨mul_ne_zero (generalPrefix_nonzero o t) (pow_ne_zero _ hq.ne_zero)⟩
  letI : NeZero ((o.head.take t).prod*q^e) := (inferInstance : NeZero level)
  have hactual : chargeWeight N o.z (q^e) ≤ ((N : ℝ)/6*(price : ℝ))*volume N o.z/(fullVolumeQ o.head : ℝ) := by
    apply charge_of_unit_targets
    intro target units
    obtain ⟨a, ev, principal, mass, moment⟩ := progression_coefficients (k := k) (t := t)
      ho design.root hq hz hy he he2 active target units logCap hlog
    have hbound := Ideal.expanded_re_le (K := 2) grh (by decide) ho small ha hb (degree_bound o ho hy he2)
      (chain_bound o hq he) a principal ph mass moment hsp
    apply le_trans _ hbound
    let set := ((candidates N o.z).filter (fun p => q^e ∣ N-p)).filter
      (fun p => ∀ ℓ ∈ o.head, p%ℓ ≠ target ℓ%ℓ)
    have facts {p : ℕ} (hp : p ∈ set) :
        p ∈ candidates N o.z ∧ q^e ∣ N-p ∧ ∀ ℓ ∈ o.head, p%ℓ ≠ target ℓ%ℓ := by
      obtain ⟨hd,hw⟩ := Finset.mem_filter.mp hp
      exact ⟨(Finset.mem_filter.mp hd).1,(Finset.mem_filter.mp hd).2,hw⟩
    apply screened_weight_le a (fun n => (apValue o k t b N q e target n : ℝ))
      (fun n _ _ hc => by simpa only [Complex.ofReal_ratCast] using ev n hc)
      (fun n => (Rat.cast_nonneg (K := ℝ)).mpr (apValue_nonneg design.root target)) set
    · intro p hp
      obtain ⟨hcan,hd,_⟩ := facts hp
      obtain ⟨rg, prime, notDiv, _, _⟩ := Finset.mem_filter.mp hcan
      obtain ⟨hZ, hN⟩ := Finset.mem_Ico.mp rg
      have h2 : p.Coprime 2 := prime.coprime_iff_not_dvd.mpr (fun dvd =>
        (show p ≠ 2 by have := ho.z_min; omega) ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp dvd))
      have hqp : p.Coprime q := prime.coprime_iff_not_dvd.mpr (fun dvd => by
        have eq := (Nat.prime_dvd_prime_iff_eq prime hq).mp dvd
        have dq : q ∣ N-p := (dvd_pow_self q (by omega : e ≠ 0)).trans hd
        have dsub : p ∣ N-p := dvd_trans (eq ▸ dvd_refl q : p ∣ q) dq
        exact notDiv ((Nat.dvd_sub_iff_left hN.le (dvd_refl p)).mp dsub))
      refine ⟨prime.pos,hN.le,h2, ?_⟩
      exact (general_large_prime_coprime_head prime hZ (fun _ h => List.mem_of_mem_take h)).mul_right (hqp.pow_right e)
    · intro p hp
      exact (Finset.mem_filter.mp (facts hp).1).2.1
    · intro p hp
      obtain ⟨hcan,hd,hw⟩ := facts hp
      have hN := (Finset.mem_Ico.mp (Finset.mem_filter.mp hcan).1).2.le
      have eq := apValue_one (k := k) (t := t) design.root target ((Nat.modEq_iff_dvd' hN).mpr hd) hw
      exact_mod_cast eq.ge
  rw [eqFee]
  refine (div_le_div_of_nonneg_right hactual (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  unfold normalizer
  ring

end Ideal
