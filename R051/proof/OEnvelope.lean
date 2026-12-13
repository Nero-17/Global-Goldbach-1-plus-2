import OPrefix
import ODesign
import OnePlusTwoGRH.Blocks.CertifiedCatalog

/- Ordinary estimates on an extended half-line. Adapted for Q248 from
   Change of Basis Project, revision 386c0473, Apache 2.0.
   The old cube cutoff, charge coefficients and numerical checks are retained. -/
namespace Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Blocks
open scoped BigOperators Classical

def RaySound (v : Coeff) (o : OrdinaryParams) : Prop :=
  ∀ {N q e : ℕ}, GRH → o.lo ≤ N → N < 4002000000000000000 → Even N → q.Prime →
    o.z ≤ q → q < o.y → 1 ≤ e → e ≤ 2 → ∀ g : ℚ, Real.log (q : ℝ) ≤ (g : ℝ) →
    chargeWeight N o.z (q^e)/2 ≤ normalizer N o.z * (v.atCap q e g : ℝ)

theorem prefixCoeff_sound {o : OrdinaryParams} (ho : o.Valid) (hr : o.hi < 2^200) (i : ℕ) :
    RaySound (prefixCoeff o i) o := by
  intro N q e h ha hb _ hq hz hy he he2 g hg
  have hfee := Ideal.progression_cap (depth := i) g hg h ho hr ha hb hq hz hy he he2
  rw [feeCap_linear ho hq hz hy he i g hg] at hfee
  simpa only [prefixCoeff,Coeff.atCap,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_sub,
    Rat.cast_natCast,Rat.cast_one,Rat.cast_pow] using hfee

theorem ray_point {v : Coeff} {o : OrdinaryParams} {N q a b mid e : ℕ}
    (sound : RaySound v o) (hs : 0 ≤ v.s) (hd : 0 ≤ v.h)
    (hGRH : GRH) (ho : o.Valid) (hA : o.lo ≤ N) (hB : N < 4002000000000000000) (hEven : Even N)
    (hz : o.z ≤ a) (hy : b < o.y) (hl : a ≤ q) (hr : q ≤ b) (hq : q.Prime)
    (hm : 0 < mid) (hms : mid < 2^200) (he : e = 1 ∨ e = 2) :
    chargeWeight N o.z (q^e)/2 ≤ normalizer N o.z * ((v.line a b mid e).atPoint a q : ℝ) := by
  let g := tangent a mid (sharpLog mid)
  have hT : Real.log (q : ℝ) ≤ (g.atPoint a q : ℝ) := by
    apply tangent_point (by exact_mod_cast hm) hq.pos
    simpa using sharpLog_sound hm hms
  have hT0 : (0 : ℚ) ≤ g.atPoint a q := by
    exact_mod_cast (Real.log_nonneg (by exact_mod_cast hq.one_lt.le)).trans hT
  have hQ := (normalizer_pos (Z := o.z) (by have := ho.lo_min; omega : 0 < N)).le
  refine (sound hGRH hA hB hEven hq (hz.trans hl) (hr.trans_lt hy) (by omega) (by omega)
    (g.atPoint a q) hT).trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K := ℝ)).mpr ?_) hQ)
  have qa : (1 : ℚ) < a := by exact_mod_cast (by have := ho.z_min; omega : 1 < a)
  have lq : (a : ℚ) ≤ q := by exact_mod_cast hl
  have rq : (q : ℚ) ≤ b := by exact_mod_cast hr
  have eta : chargeEta q e ≤ chargeEta b e := by
    unfold chargeEta
    exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _
  have hlin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eta hs) hT0
  have hp := mul_le_mul_of_nonneg_left (poleLine_point qa lq rq he) hd
  rw [Coeff.atCap,Coeff.line,linearPrice_point]
  simpa only [div_eq_mul_inv,one_mul] using add_le_add (add_le_add (le_refl v.c) hlin) hp

open OnePlusTwoGRH.Hybrid

theorem rounded_atom {o : OrdinaryParams} {k t b : ℕ} {v : Blocks.Coeff}
    (ho : o.Valid) (small : o.hi < 2^200) (design : CheckedDesign o k t b)
    (covers : coversCoefficients v o k t b) : RaySound v o := by
  intro N q e grh ha hb _ hq hz hy he he2 L hL
  refine (Ideal.quadratic_charge_cap L hL grh ho small ha hb hq hz hy he he2 design).trans ?_
  have pos := (normalizer_pos (Z := o.z) (by have := ho.lo_min; omega : 0 < N)).le
  apply mul_le_mul_of_nonneg_left _ pos
  apply (Rat.cast_le (K := ℝ)).mpr
  obtain ⟨c,s,h⟩ := covers
  have eta : (0 : ℚ) ≤ chargeEta q e := by exact_mod_cast chargeEta_nonneg hq he
  have L0 : (0 : ℚ) ≤ L := by
    exact_mod_cast (Real.log_nonneg (by exact_mod_cast hq.one_lt.le : (1 : ℝ) ≤ q)).trans hL
  have q1 : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
  exact add_le_add (add_le_add c (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s eta) L0))
    (div_le_div_of_nonneg_right h (mul_nonneg (sub_nonneg.mpr q1) (pow_nonneg (by positivity) _)))

def CatalogSound (o : OrdinaryParams) (heads : Array DesignQuote) : Prop :=
  ∀ j : Fin heads.size, RaySound (heads[j.val]'j.isLt).coeff o

theorem choose_sound {o : OrdinaryParams} {heads : Array DesignQuote}
    (h : Ideal.CatalogSound o heads) (ho : o.Valid) (hr : o.hi < 2^200) (i : ℕ) :
    RaySound (choose o heads i) o := by
  unfold choose
  split
  · next hi => exact h ⟨i,hi⟩
  · exact Ideal.prefixCoeff_sound ho hr _

theorem catalog_atoms {o : OrdinaryParams} {entries : Array DesignQuote} (ho : o.Valid)
    (hr : o.hi < 2^200) (ok : CatalogChecks o entries) : Ideal.CatalogSound o entries := by
  intro j
  obtain ⟨h,c⟩ := ok j
  exact Ideal.rounded_atom ho hr h c

end Ideal
