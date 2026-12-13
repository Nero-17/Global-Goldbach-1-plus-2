import VBill
import VSource
import JPriceUnits
import OnePlusTwoGRH.Hybrid.MacroPayment

/- Adapted from OnePlusTwoGRH.Hybrid ReleaseLedger, GroupedRelease,
   SplitGeometry, MacroLayout and MacroPayment at 386c0473.
   The row counts are evaluated at N and the envelope at S. -/
namespace Ideal51

open Ideal
open OnePlusTwoGRH OnePlusTwoGRH.Wide OnePlusTwoGRH.Hybrid
open scoped BigOperators Classical

theorem v_switching_of_relative_bands {d : CellData} {sw : SwitchSupportData} {n k cut den : ℕ}
    (row : Fin n → PriceRow) (payment : Fin n → LowPayment) (bands : Fin k → ProductBand)
    (owner : Fin n → Fin k) {L : ℝ} (endTicks : ℕ)
    (support : sw.Valid d) (ha : 0 < d.A) (hab : d.A ≤ d.B) (hd : 0 < den)
    (axes : sw.wheel.toFinset ⊆ ordinaryAxes d.Z) (hlog : Real.log (d.B : ℝ) ≤ L) (hL : 2 ≤ L)
    (cover : ∀ N < d.B, ∀ t ∈ generalTriples d sw N, ∃ i, (row i).inside t)
    (counts : ∀ i, (payment i).Valid (row i) d sw.wheel.toFinset cut den)
    (contain : ∀ i, (bands (owner i)).contains (row i))
    (prices : ∀ j, (bands j).Priced d sw L)
    (same : ∀ i, (row i).weightTicks = (bands (owner i)).ticks)
    (tally : ∀ j, (∑ i ∈ Finset.univ.filter (fun i => owner i=j), (payment i).mass (row i) den) ≤ (bands j).mass)
    (cap : 3*((scaledTotal bands + endTicks : ℕ) : ℚ) ≤
      (2*den*(priceScale : ℚ))*((d.A : ℚ)*wheelVolumeQ (ordinaryAxes d.Z))*((d.switchNum : ℚ)/d.switchDen))
    (grh : GRH) : Ideal51.Bound d := by
  let m := fun i => (payment i).mass (row i) den
  let total := ∑ i, m i*(bands (owner i)).ticks
  let units := (total : ℚ)/(2*den*priceScale)
  have ht : total ≤ scaledTotal bands + endTicks :=
    (sum_by_band m bands owner tally).trans (Nat.le_add_right _ _)
  have denom : (0 : ℚ) < 2*den*priceScale := by
    have pos : (0 : ℚ) < den := by exact_mod_cast hd
    positivity
  have budget : 3*units ≤ ((d.A : ℚ)*wheelVolumeQ (ordinaryAxes d.Z))*((d.switchNum : ℚ)/d.switchDen) := by
    change 3*((total : ℚ)/(2*den*priceScale)) ≤ _
    rw [← mul_div_assoc]
    apply (div_le_iff₀ denom).mpr
    have step := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht : (total : ℚ) ≤ _) (by norm_num : (0 : ℚ) ≤ 3)
    exact (step.trans cap).trans_eq (by ring)
  intro N S hl hu
  let ratio := volume N d.Z / fullHeadVolume d.Z
  let f := generalTripleTerm d S
  have nonneg (t : Triple) : 0 ≤ f t := mul_nonneg (weight_nonneg' _ _) (Nat.cast_nonneg _)
  have join := sum_covered_le (vTriples d sw N S) (fun i => vRow (row i) d sw N S) f nonneg (by
    intro t h
    obtain ⟨M,hm,ht⟩ := v_cover support hu h
    obtain ⟨i,hi⟩ := cover M hm t ht
    exact ⟨i, Finset.mem_filter.mpr ⟨h,hi⟩⟩)
  have piece (i : Fin n) : (∑ t ∈ vRow (row i) d sw N S, f t) ≤
      ratio * (((m i*(bands (owner i)).ticks : ℕ) : ℝ)/(2*den*priceScale)) := by
    have hcost := LowPayment.pays (counts i) hd axes grh
    have hw := ProductBand.weight (contain i) (prices _) (same i).ge ha hab hL
    have b := v_bill_of_count (N := N) (S := S) (row := row i) (sw := sw) ha hl hu hlog hL
      (show 0 ≤ ((m i : ℝ)/(2*den)) by positivity) (hcost N) hw
    apply b.trans_eq
    rw [same]
    push_cast
    dsimp only [ratio]
    ring
  apply j_units (d := d) (N := N) (S := S) ha hl _ budget
  refine ((v_le support N S hu).trans (join.trans (Finset.sum_le_sum (fun i _ => piece i)))).trans_eq ?_
  have numeric : (units : ℝ) = (total : ℝ)/(2*(den : ℝ)*priceScale) := by
    dsimp [units]
    push_cast
    ring
  rw [numeric,← Finset.mul_sum]
  change ratio * _ = ratio * _
  apply congrArg (fun v : ℝ => ratio*v)
  dsimp only [total]
  simp only [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]

private theorem v_sum_positions {α : Type} (xs : List α) (f : α → ℕ) :
    (∑ i : Fin xs.length, f xs[i.val]) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (∑ i : Fin (xs.length+1), f (x::xs)[i.val]) = _
    rw [Fin.sum_univ_succ]
    change f x + (∑ i : Fin xs.length, f xs[i.val]) = f x + (xs.map f).sum
    exact congrArg (fun z => f x+z) ih

theorem v_switching_of_grouped_rows {d : CellData} {sw : SwitchSupportData} {k cut den : ℕ}
    (bands : Fin k → ProductBand) (rows : Fin k → List BandEntry) (endTicks : ℕ)
    {L : ℝ} (support : sw.Valid d) (ha : 0 < d.A) (hab : d.A ≤ d.B) (hd : 0 < den)
    (axes : sw.wheel.toFinset ⊆ ordinaryAxes d.Z) (hlog : Real.log (d.B : ℝ) ≤ L) (hL : 2 ≤ L)
    (cover : ∀ N < d.B, ∀ t ∈ generalTriples d sw N, ∃ j, ∃ x ∈ rows j, x.price.inside t)
    (valid : ∀ j, ∀ x ∈ rows j, x.pay.Valid x.price d sw.wheel.toFinset cut den)
    (bounds : ∀ j, ∀ x ∈ rows j, (bands j).contains x.price)
    (prices : ∀ j, (bands j).Priced d sw L)
    (same : ∀ j, ∀ x ∈ rows j, x.price.weightTicks = (bands j).ticks)
    (mass : ∀ j, ((rows j).map (BandEntry.mass den)).sum ≤ (bands j).mass)
    (cap : 3*((scaledTotal bands + endTicks : ℕ) : ℚ) ≤
      (2*den*(priceScale : ℚ))*((d.A : ℚ)*wheelVolumeQ (ordinaryAxes d.Z))*((d.switchNum : ℚ)/d.switchDen))
    (grh : GRH) : Ideal51.Bound d := by
  classical
  let I := (j : Fin k) × Fin (rows j).length
  let e := Fintype.equivFin I
  let entry := fun i : I => (rows i.1)[i.2.val]
  let owner := fun (i : Fin (Fintype.card I)) => (e.symm i).1
  let r := fun (i : Fin (Fintype.card I)) => (entry (e.symm i)).price
  let p := fun (i : Fin (Fintype.card I)) => (entry (e.symm i)).pay
  have mem (i : Fin (Fintype.card I)) : entry (e.symm i) ∈ rows (owner i) := List.getElem_mem _
  apply v_switching_of_relative_bands (row := r) (payment := p) (bands := bands) (owner := owner)
    endTicks support ha hab hd axes hlog hL _ (fun i => valid _ _ (mem i))
    (fun i => bounds _ _ (mem i)) prices (fun i => same _ _ (mem i)) _ cap grh
  · intro N hn t ht
    obtain ⟨j,x,hx,hinside⟩ := cover N hn t ht
    obtain ⟨idx,hidx,hval⟩ := List.getElem_of_mem hx
    let i : I := ⟨j,idx,hidx⟩
    refine ⟨e i, ?_⟩
    change (entry (e.symm (e i))).price.inside t
    rw [Equiv.symm_apply_apply]
    change (rows j)[idx].price.inside t
    rw [hval]
    exact hinside
  · intro j
    rw [Finset.sum_filter]
    let F := fun i : I => if i.1=j then BandEntry.mass den (entry i) else 0
    have swap : (∑ i : Fin (Fintype.card I), if owner i=j then (p i).mass (r i) den else 0) =
        ∑ i : I, F i :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [swap]
    change (∑ i : (a : Fin k) × Fin (rows a).length, F i) ≤ _
    rw [Fintype.sum_sigma]
    have H (a : Fin k) : (∑ i : Fin (rows a).length, F ⟨a,i⟩) =
        if a=j then ((rows a).map (BandEntry.mass den)).sum else 0 := by
      by_cases eq : a=j
      · simpa only [F,entry,eq,if_true] using v_sum_positions (rows a) (BandEntry.mass den)
      · simp [F,eq]
    simp only [H, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact mass j

theorem v_switching_of_shared_routes {src d : CellData} {sw : SwitchSupportData} {k keep cut den threshold : ℕ}
    (stock : Array ReleaseBox) (key : Fin k → BandKey) (shape : Fin k → ProductBand)
    (w : Fin k → ℕ) (endTicks : ℕ) {L : ℝ} (z : d.Z=src.Z) (top : d.B ≤ src.B)
    (support : sw.Valid d) (ha : 0 < d.A) (ab : d.A ≤ d.B) (hd : 0 < den)
    (axes : sw.wheel.toFinset ⊆ ordinaryAxes d.Z) (log : Real.log (d.B : ℝ) ≤ L) (logMin : 2 ≤ L)
    (facts : ∀ i < stock.size, (stock.getD i default).Valid sw.wheel.toFinset)
    (chain : checkBoxChain (sw.factorCap+1) d.Y (stock.toList.map ReleaseBox.interval) = true)
    (sorted : ascendingFrom 0 (stock.toList.map ReleaseBox.lo) = true)
    (limit : checkDegreeLimit stock src.Z src.B keep = true)
    (routes : ∀ deg < keep, ∀ i ∈ entryIds stock src.Z src.B deg,
      ∃ j, key j = ⟨deg,smallTag stock threshold i⟩)
    (groups : ∀ j, routedCheck stock src threshold cut den (key j) (shape j) = true)
    (prices : ∀ j, ((shape j).withTicks (w j)).Priced d sw L)
    (cash : 3*((scaledTotal (fun j => (shape j).withTicks (w j)) + endTicks : ℕ) : ℚ) ≤
      (2*(den : ℚ)*priceScale)*((d.A : ℚ)*wheelVolumeQ (ordinaryAxes d.Z))*((d.switchNum : ℚ)/d.switchDen))
    (grh : GRH) : Ideal51.Bound d := by
  let band := fun j => (shape j).withTicks (w j)
  have good (j : Fin k) := routedFacts (d := d) (w j) z facts (groups j)
  apply v_switching_of_grouped_rows (d := d) (sw := sw) (cut := cut) (den := den)
    band (fun j => routedRows stock src.Z src.B threshold cut (key j) (band j)) endTicks
    support ha ab hd axes log logMin ?_ (fun j x hx => ((good j).1 x hx).1)
    (fun j x hx => ((good j).1 x hx).2.1) prices (fun j x hx => ((good j).1 x hx).2.2)
    (fun j => (good j).2) cash grh
  intro N hN t ht
  let family := { d with B := src.B }
  let placeholder : ProductBand := ⟨1,1,0,0,0⟩
  obtain ⟨deg,_,x,hx,inside⟩ := entry_covered (stock := stock) (d := family) (sw := sw) (cut := cut)
    (N := N) (t := t) (fun _ => placeholder) chain sorted (hN.trans_le top) ht
  have limit' : checkDegreeLimit stock d.Z src.B keep = true := z.symm ▸ limit
  have small := degree_lt_of_entry (stock := stock) (z := d.Z) (B := src.B) (keep := keep)
    (degree := deg) (b := placeholder) sorted limit' hx
  obtain ⟨i,hi,xval⟩ := List.mem_map.mp hx
  have hs : i ∈ entryIds stock src.Z src.B deg := z ▸ hi
  obtain ⟨j,eq⟩ := routes deg small i hs
  have kMem : i ∈ partIds stock src.Z src.B threshold (key j) := by
    rw [eq]
    exact List.mem_filter.mpr ⟨hs,by simp⟩
  refine ⟨j,_,List.mem_map.mpr ⟨i,kMem,rfl⟩,?_⟩
  rw [eq]
  rw [← xval] at inside
  exact inside

theorem v_lowMacro_switching {m : LowMacro} {d : CellData} {sw : SwitchSupportData}
    (geometry : m.Valid sw.wheel.toFinset (sw.factorCap+1))
    (hz : d.Z = m.Z) (hy : d.Y = m.Y) (hb : d.B ≤ m.top)
    (support : sw.Valid d) (a : 0 < d.A) (ab : d.A ≤ d.B)
    (wheel : sw.wheel.toFinset ⊆ ordinaryAxes d.Z) {L : ℝ}
    (log : Real.log (d.B : ℝ) ≤ L) (logMin : 2 ≤ L)
    (weights : Fin m.bands.size → ℕ) (endpointTicks : ℕ)
    (prices : ∀ i : Fin m.bands.size, (m.bands[i.val].2.withTicks (weights i)).Priced d sw L)
    (cap : 3*((scaledTotal (fun i : Fin m.bands.size => m.bands[i.val].2.withTicks (weights i)) + endpointTicks : ℕ) : ℚ) ≤
      (2*(4096 : ℚ)*priceScale)*((d.A : ℚ)*wheelVolumeQ (ordinaryAxes d.Z))*((d.switchNum : ℚ)/d.switchDen)) :
    GRH → Ideal51.Bound d := by
  apply v_switching_of_shared_routes (src := m.source) (threshold := m.threshold) (keep := m.limit)
    (den := 4096) (cut := m.cut) m.stock (fun i : Fin m.bands.size => m.bands[i.val].1)
    (fun i => m.bands[i.val].2) weights endpointTicks hz hb support a ab (by decide) wheel log logMin
    geometry.stock (hy ▸ geometry.chain) geometry.sorted geometry.limit _ geometry.groups prices cap
  intro deg hd i hi
  exact m.route_exists (geometry.routes deg hd) hi

theorem v_switching_of_payment {m : LowMacro} {d : CellData} {sw : SwitchSupportData}
    (geometry : m.Valid sw.wheel.toFinset (sw.factorCap+1))
    (hz : d.Z=m.Z) (hy : d.Y=m.Y) (hb : d.B ≤ m.top) (support : sw.Valid d)
    (ha : 0<d.A) (ab : d.A≤d.B) (wheel : sw.wheel.toFinset ⊆ ordinaryAxes d.Z)
    {L : ℝ} (log : Real.log (d.B : ℝ) ≤ L) (minimum : 2 ≤ L) (w : ℕ → ℕ) (edge : ℕ)
    (prices : ∀ i : Fin m.bands.size, (m.bands[i.val].2.withTicks (w i.val)).Priced d sw L)
    (cash : MacroPayment m d w edge) : GRH → Ideal51.Bound d :=
  v_lowMacro_switching geometry hz hy hb support ha ab wheel log minimum (fun i => w i.val) edge prices cash.bound

end Ideal51
