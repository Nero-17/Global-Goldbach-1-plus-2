import OEnvelope
import OLedger
import OGeometry

/- Ordinary estimates on an extended half-line. Adapted for Q248 from
   Change of Basis Project, revision 386c0473, Apache 2.0.
   The old cube cutoff, charge coefficients and numerical checks are retained. -/
namespace Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Blocks
open scoped BigOperators Classical

theorem model_run {m : ℕ → Coeff} {o : OrdinaryParams} {r : Block}
    (sound : ∀ i, RaySound (m i) o) (ho : o.Valid) (hs : o.hi < 2^200)
    (hc : modelCheck o m r = true) (mom : Moments r.lo r.hi r.k r.total) :
    RayTicks o r.lo r.hi r.cash r.credits := by
  simp only [modelCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hI,hm⟩,hpos⟩,hmode⟩,hf⟩,hg⟩,hcredit⟩ := hc
  have hpaid : RayTicks o r.lo r.hi r.cash [] := by
    unfold RayTicks Block.cash
    rw [ticks_add]
    apply RayRun.of_lines ho mom hf hg
    intro N q h hA hB he hcub hmem
    obtain ⟨hinterval,hpr⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hinterval
    have hb : r.hi-1 < o.y := by omega
    have hq : q ≤ r.hi-1 := by omega
    have h1 := ray_point (sound r.depth) hpos.1 hpos.2 h ho hA hB he hI.1 hb hl hq hpr hm.1 hm.2
      (Or.inl rfl : (1 : ℕ) = 1 ∨ 1 = 2)
    rw [halfCharge,mul_add]
    apply add_le_add (by simpa only [pow_one] using h1)
    cases hsm : r.sm with
    | off =>
      rw [hsm] at hmode
      have hoff : o.hi ≤ r.lo^3 := of_decide_eq_true hmode
      have hq3 := hoff.trans (Nat.pow_le_pow_left hl 3)
      simp [modelSquare,Line.atPoint,not_lt.mpr hq3]
    | progression i =>
      rw [hsm] at hmode
      have hp : 0 ≤ (m i).s ∧ 0 ≤ (m i).h := of_decide_eq_true hmode
      have h2 := ray_point (sound i) hp.1 hp.2 h ho hA hB he hI.1 hb hl hq hpr hm.1 hm.2
        (Or.inr rfl : (2 : ℕ) = 1 ∨ 2 = 2)
      apply le_trans _ h2
      split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun p _ => weight_nonneg' N p) (by norm_num)
    | geometry =>
      rw [hsm] at hmode
      have hgeo := Ideal.geom_point ho hs hA hB hcub he (by have := ho.z_min; omega : 0 < r.lo) hl hq
        (of_decide_eq_true hmode : 0 ≤ o.geomValues.2)
      apply le_trans _ hgeo
      split_ifs
      · exact le_rfl
      · exact div_nonneg (Finset.sum_nonneg fun p _ => weight_nonneg' N p) (by norm_num)
  by_cases c : r.credit = true
  · simp only [c,ite_true,decide_eq_true_eq] at hcredit
    rw [Block.credits,if_pos c]
    obtain ⟨he,hp⟩ := hcredit
    rw [he] at hpaid ⊢
    exact RayRun.credit hp hpaid
  · simpa only [Block.credits,if_neg c] using hpaid

theorem indexed_sound {o : OrdinaryParams} {m : ℕ → Coeff} {pt : ℕ → Endpoint}
    {a b : ℕ} {rs : List IndexedBlock} (hp : ∀ x, Endpoint.known 19 (pt x))
    (hmodel : ∀ i, RaySound (m i) o) (ho : o.Valid) (hr : o.hi < 2^200)
    (hc : indexedCheck pt m o b a rs = true) :
    a ≤ b ∧ RayTicks o a b (rs.map IndexedBlock.cash).sum [] := by
  induction rs generalizing a with
  | nil =>
    have he : a = b := by simpa only [indexedCheck,beq_iff_eq] using hc
    subst b
    refine ⟨le_rfl,?_⟩
    simpa [RayTicks,ticks] using (RayRun.empty (o := o) (a := a) (b := a) (by simp [chargePrimes]))
  | cons r rs ih =>
    simp only [indexedCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
    obtain ⟨⟨⟨he,hl⟩,hcheck⟩,hrest⟩ := hc
    subst a
    obtain ⟨ht,tail⟩ := ih hrest
    have hm := endpoints_moments (a := pt r.left) (b := pt r.right) hl (hp r.left) (hp r.right)
    have hhead := Ideal.model_run hmodel ho hr hcheck hm
    refine ⟨hl.trans ht,?_⟩
    exact joinRayTicks (o := o) (a := (pt r.left).x) (mid := (pt r.right).x) (b := b)
      (x := r.cash) (y := (rs.map IndexedBlock.cash).sum) (cs := []) (ds := []) hl ht hhead tail

end Ideal
