import VBill
import VSource
import JPriceUnits
import OnePlusTwoGRH.Peak.SwitchPages

/- Adapted from OnePlusTwoGRH.Peak.RowBook and Peak.SwitchPages,
   Change of Basis Project, revision 386c0473. -/
namespace Ideal51

open Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Wide OnePlusTwoGRH.Hybrid OnePlusTwoGRH.Peak
open scoped BigOperators

private theorem v_peak_map_bill {d : CellData} {sw : SwitchSupportData} {N S : ℕ} {L : ℚ} (rows : List FarRow)
    (hA : 0<d.A) (lo : d.A≤S) (hi : S<d.B) (hlog : Real.log (d.B:ℝ) ≤ (L:ℝ))
    (hL : 2≤(L:ℝ)) (axes : sw.wheel.toFinset ⊆ ordinaryAxes d.Z) (grh : GRH)
    (prices : ∀ r∈rows, r.Valid d sw.wheel.toFinset)
    (weights : ∀ r∈rows, RowWeightBound r.row d sw true (L:ℝ)) :
    (rows.map (fun r => ∑ t ∈ vRow r.row d sw N S, generalTripleTerm d S t)).sum ≤
      (volume N d.Z/fullHeadVolume d.Z) * ((listCash rows:ℝ)/(2*priceScale)) := by
  induction rows with
  | nil => simp [listCash]
  | cons r rs ih =>
    have tail := ih (fun s hs => prices s (List.mem_cons_of_mem _ hs))
      (fun s hs => weights s (List.mem_cons_of_mem _ hs))
    have hp : 0 ≤ r.pairs := by unfold FarRow.pairs scalarPairs; split_ifs <;> positivity
    have head := v_bill_of_count (N := N) (S := S) hA lo hi hlog hL (Rat.cast_nonneg.mpr hp)
      (fun _ hq hz => FarRow.valid_count (prices r (by simp)) grh axes hq hz) (weights r (by simp))
    rw [List.map_cons,List.sum_cons]
    apply (add_le_add head tail).trans_eq
    have cc : ((doubleCount r:ℕ):ℝ)=2*(r.pairs:ℝ) := by exact_mod_cast doubleCount_eq r
    simp only [listCash,List.map_cons,List.sum_cons,rowCash,Nat.cast_add,Nat.cast_mul,cc] at *
    ring

theorem v_peak_switching_of_list {d : CellData} {sw : SwitchSupportData} {L : ℚ} (rows : List FarRow)
    (valid : sw.Valid d) (axes : sw.wheel.toFinset ⊆ ordinaryAxes d.Z)
    (hA : 0<d.A) (hlog : Real.log (d.B:ℝ)≤(L:ℝ)) (hL : 2≤(L:ℝ))
    (cover : ∀ N<d.B, ∀ t ∈ generalTriples d sw N, ∃ r∈rows, r.row.inside t)
    (prices : ∀ r∈rows, r.Valid d sw.wheel.toFinset)
    (weights : ∀ r∈rows, RowWeightBound r.row d sw true (L:ℝ))
    (budget : 3*((listCash rows:ℚ)/(2*priceScale)) ≤
      ((d.A:ℚ)*wheelVolumeQ (ordinaryAxes d.Z))*((d.switchNum:ℚ)/d.switchDen))
    (grh : GRH) : Ideal51.Bound d := by
  classical
  intro N S lo hi
  apply j_units (N := N) (S := S) hA lo _ budget
  have hf (t : Triple) : 0 ≤ generalTripleTerm d S t :=
    mul_nonneg (weight_nonneg' _ _) (Nat.cast_nonneg _)
  have cov := cover_sum (vTriples d sw N S) rows (fun r => r.row.inside) (generalTripleTerm d S) hf
  have covers (t : Triple) (ht : t ∈ vTriples d sw N S) : ∃ r∈rows, r.row.inside t := by
    obtain ⟨M,hM,hMt⟩ := v_cover valid hi ht
    exact cover M hM t hMt
  rw [Finset.filter_true_of_mem covers] at cov
  have pay := v_peak_map_bill (N := N) (S := S) rows hA lo hi hlog hL axes grh prices weights
  have h := (v_le valid N S hi).trans (cov.trans pay)
  simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] using h

theorem v_switching_of_pages {d : CellData} {sw : SwitchSupportData} {L : ℚ}
    (ps : List Bin) (ss : List RightBin) (D C : ℕ → ProductBand) (qs : List ℕ) (cash : ℕ → ℕ)
    (nd : qs.Nodup) (floor : ∀ q∈qs, d.Z≤q)
    (complete : ∀ q, q∈Finset.Icc d.Z sw.qCap → q.Prime → q∈qs)
    (valid : sw.Valid d) (axes : sw.wheel.toFinset ⊆ ordinaryAxes d.Z)
    (hA : 0 < d.A) (hAB : d.A ≤ d.B) (hY : sw.qCap < d.Y)
    (hlog : Real.log (d.B:ℝ)≤(L:ℝ)) (hL : 2≤L)
    (stop : ℕ) (rstop : d.B≤d.Z*stop*stop)
    (leftChain : checkBoxChain stop d.Y (ps.map Bin.interval)=true)
    (rightChain : checkBoxChain (sw.factorCap+1) d.Y (ss.map RightBin.interval)=true)
    (edges : ∀ p∈ps, ∀ s∈ss, s.hi ≤ p.hi ∨ p.hi ≤ s.lo)
    (peaks : ∀ p∈ps,p.Valid sw.wheel.toFinset)
    (right : GRH → ∀ s∈ss,s.Bound)
    (diagPaid : ∀ i,(D i).Paid d L qs) (crossPaid : ∀ i,(C i).Paid d L qs)
    (tested : ∀ z∈ps.zipIdx, pageCheck z.1 z.2 ss D C d (cash z.2)=true)
    (budget : 3*((((ps.zipIdx.map (fun z => cash z.2)).sum:ℕ):ℚ)/(2*priceScale)) ≤
      ((d.A:ℚ)*wheelVolumeQ (ordinaryAxes d.Z))*((d.switchNum:ℚ)/d.switchDen)) :
    GRH → Ideal51.Bound d := by
  intro grh
  apply v_peak_switching_of_list ((dataPages ps ss D C).map PageEntry.far) valid axes hA hlog
    (by exact_mod_cast hL) (dataPages_cover ps ss D C stop rstop leftChain rightChain edges) _ _ _ grh
  · intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have facts := page_facts he
    exact e.valid (page_geoms tested he) (peaks _ facts.1) (fun s hs => right grh s (facts.2.1 s hs))
  · intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    have g := of_decide_eq_true (Bool.and_eq_true_iff.mp (page_geoms tested he)).1
    have bk : e.band.Paid d L qs := by
      rcases (page_facts he).2.2 with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact hi ▸ diagPaid i
      · exact hi ▸ crossPaid i
    exact e.band.weight qs nd complete hA hAB hL hY g.2.2.1 g.2.2.2.1 g.2.2.2.2
      (ProductBand.toPay bk floor) e.ticks.le
  · rwa [pages_cash tested]

end Ideal51
