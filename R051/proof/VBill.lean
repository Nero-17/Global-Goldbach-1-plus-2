import VCore
import OnePlusTwoGRH.Hybrid.RowPrice

/- Adapted from OnePlusTwoGRH.Hybrid.bill_of_count at 386c0473.
   Virtual endpoint S controls the prices. Real N controls all wheel classes. -/
namespace Ideal

open scoped BigOperators Classical
open OnePlusTwoGRH OnePlusTwoGRH.Wide OnePlusTwoGRH.Hybrid

theorem v_bill_of_count {row : PriceRow} {d : CellData} {sw : SwitchSupportData} {N S : ℕ}
    {cubic : Bool} {L pairs : ℝ} (hA0 : 0 < d.A) (ha : d.A ≤ S) (hb : S < d.B)
    (hlog : Real.log (d.B : ℝ) ≤ L) (hL : 2 ≤ L) (hpair : 0 ≤ pairs)
    (hcount : ∀ q, q.Prime → d.Z ≤ q →
      ((sortedPairs sw.wheel.toFinset row.left row.right N q).card : ℝ) ≤
        pairs * (volume N d.Z / fullHeadVolume d.Z))
    (hweight : RowWeightBound row d sw cubic L) :
    (∑ t ∈ vRow row d sw N S, generalTripleTerm d S t) ≤
      (volume N d.Z / fullHeadVolume d.Z) * (pairs * ((row.weightTicks : ℝ)/priceScale)) := by
  let source := vRow row d sw N S
  let qs := row.qSupport d sw
  let ratio := volume N d.Z / fullHeadVolume d.Z
  have maps (t : Triple) (ht : t ∈ source) : t.1 ∈ qs :=
    row_q_support (sw := {sw with wheel := []}) hb
      (v_mem (d := d) (sw := sw) (N := N) (S := S) (t := t) (Finset.mem_filter.mp ht).1) (Finset.mem_filter.mp ht).2
  have fiber_bound (q : ℕ) (hq : q ∈ qs) :
      (∑ t ∈ source.filter (fun t => t.1=q), generalTripleTerm d S t) ≤
        (pairs * ratio) * row.charged d cubic L q := by
    let fiber := source.filter (fun t => t.1=q)
    have hcard : fiber.card ≤ (sortedPairs sw.wheel.toFinset row.left row.right N q).card := by
      apply Finset.card_le_card_of_injOn Prod.snd
      · rintro ⟨q',r,s⟩ ht
        obtain ⟨hrow, eq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
        change q' = q at eq
        subst q'
        obtain ⟨hh, inside⟩ := Finset.mem_filter.mp hrow
        have realMem : (q,r,s) ∈ generalTriples d sw N := (Finset.mem_filter.mp hh).1
        obtain ⟨_,_,hr,hs,_,hrs,hprod,alive⟩ := Finset.mem_filter.mp realMem
        obtain ⟨rlo,rhi,slo,shi⟩ := inside
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_,?_⟩, ?_, hrs⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨rlo,rhi⟩, hr⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨slo,shi⟩, hs⟩
        · intro p hp hmod
          apply alive p (List.mem_toFinset.mp hp)
          apply (Nat.modEq_iff_dvd' hprod.le).mp
          change (q*r*s)%p = N%p
          simpa only [Nat.mul_assoc] using hmod
      · intro t ht u hu eq
        exact Prod.ext ((Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2.trans
          (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.symm) eq
    have hc : (fiber.card : ℝ) ≤ pairs * ratio :=
      (Nat.cast_le.mpr hcard).trans (hcount q (Finset.mem_filter.mp hq).2.1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
    calc
      _ ≤ ∑ _t ∈ fiber, row.charged d cubic L q := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨hrow,eq⟩ := Finset.mem_filter.mp ht
        rw [← eq]
        exact triple_le_price_envelope (sw := {sw with wheel := []}) hA0 ha hb hlog
          (v_mem (d := d) (sw := sw) (N := N) (S := S) (t := t) (Finset.mem_filter.mp hrow).1) (Finset.mem_filter.mp hrow).2
      _ = (fiber.card : ℝ) * row.charged d cubic L q := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (price_envelope_nonneg hL hq)
  calc
    _ = ∑ q ∈ qs, ∑ t ∈ source.filter (fun t => t.1=q), generalTripleTerm d S t :=
      (Finset.sum_fiberwise_of_maps_to maps (generalTripleTerm d S)).symm
    _ ≤ ∑ q ∈ qs, (pairs * ratio) * row.charged d cubic L q := Finset.sum_le_sum fiber_bound
    _ = (pairs * ratio) * (∑ q ∈ qs, row.charged d cubic L q) := by rw [Finset.mul_sum]
    _ ≤ (pairs * ratio) * ((row.weightTicks : ℝ)/priceScale) :=
      mul_le_mul_of_nonneg_left hweight (mul_nonneg hpair (zero_le_one.trans (head_ratio_ge_one N d.Z)))
    _ = _ := by dsimp [ratio]; ring

end Ideal

