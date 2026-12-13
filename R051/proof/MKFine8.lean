import MFineGeom
import MKFinite
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.OrdinaryAllChunks
import BuchstabSwitchingK2.FiniteSlabs.OrdBinsAndHeadsSound
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwitchedAllChunks

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

/- Adapted from K2 OrdinaryBudget.cell_chen_1p2_of_ordinary_and_switched.
   Keep the difference of actual scores, including all square penalties. -/
theorem cell_mass8_of_ordinary_and_switched
    {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    {grid : SharedPrimeGrid} {totMainHi totRemHi totEndHi : ℤ} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hfg : findPrimeGrid grids c.stepInv = some grid)
    (hsw : foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi))
    (heven : Even N)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (hGrid : PrimeGridHyp grids grid dpTab c N)
    (hProg : ProgressionBoundHyp grids grid dpTab c N hGrid)
    (hSwBound :
      let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
      let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
      switchedTripleSum c.mode N Z Y ≤
        (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) *
          (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z)) :
    ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log (N : ℝ) / (N : ℝ) *
          (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ Ideal.good m then (m : ℝ) else 0) := by
  obtain ⟨d⟩ := checkCellCert_extract hchk
  have hgrid_eq : d.grid = grid := Option.some.inj (d.hFindGrid.symm.trans hfg)
  subst hgrid_eq
  have hsw_eq : (d.totMainHi, d.totRemHi, d.totEndHi) = (totMainHi, totRemHi, totEndHi) :=
    Option.some.inj (d.hSwitch.symm.trans hsw)
  rcases Prod.mk.inj hsw_eq with ⟨rfl, hsw2⟩
  rcases Prod.mk.inj hsw2 with ⟨rfl, rfl⟩
  set Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
  set Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
  have hsiR : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr d.hstepInv
  have hbDenR : (0 : ℝ) < (c.bDen : ℝ) := Nat.cast_pos.mpr d.hbDen
  have haDenR : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr d.haDen
  have hZ1 : 1 ≤ Z := Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) hsiR.le)
  have hZY : Z ≤ Y := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by exact_mod_cast d.hz_lt_y.le) hsiR.le)
  have ha42R : (4283 / 100 : ℝ) ≤ (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) haDenR]; exact_mod_cast d.ha42
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by lia
    subst hN0; simp at hlo; linarith
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hb_lt : (c.bNum : ℝ) / (c.bDen : ℝ) <
      (c.zBin : ℝ) / (c.stepInv : ℝ) + 3 * ((c.yBin : ℝ) / (c.stepInv : ℝ)) := by
    have hnat : ((c.bNum * c.stepInv : ℕ) : ℝ) < (((c.zBin + 3 * c.yBin) * c.bDen : ℕ) : ℝ) := by
      exact_mod_cast d.hb_lt_z3y
    push_cast at hnat
    have hdiv : (c.bNum : ℝ) / (c.bDen : ℝ) < ((c.zBin : ℝ) + 3 * (c.yBin : ℝ)) / (c.stepInv : ℝ) := by
      rw [div_lt_div_iff₀ hbDenR hsiR]; linarith
    have heq : ((c.zBin : ℝ) + 3 * (c.yBin : ℝ)) / (c.stepInv : ℝ) =
        (c.zBin : ℝ) / (c.stepInv : ℝ) + 3 * ((c.yBin : ℝ) / (c.stepInv : ℝ)) := by ring
    linarith
  have hNY : (N : ℝ) < Z * Y ^ 3 := by
    have hlog_lt : Real.log (N : ℝ) <
        (c.zBin : ℝ) / (c.stepInv : ℝ) + 3 * ((c.yBin : ℝ) / (c.stepInv : ℝ)) :=
      lt_of_le_of_lt hhi hb_lt
    have hexp_lt := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log hNR, Real.exp_add, show (3 : ℝ) * ((c.yBin : ℝ) / (c.stepInv : ℝ)) =
      ((3 : ℕ) : ℝ) * ((c.yBin : ℝ) / (c.stepInv : ℝ)) by push_cast; rfl, Real.exp_nat_mul] at hexp_lt
    exact hexp_lt
  have hOrd := ordinary_cert_sound_strict hchk hfg d.hCertOrd heven hlo hhi hGrid hProg
  have hXV_pos : 0 < modeVolumeX c.mode (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos c.mode hNR) (sieveVolume_pos_of_even heven Z)
  have hnet_cast : ((c.netMarginLo : ℝ) / (SCALE : ℝ)) =
      ((d.ordinaryLo : ℝ) / (SCALE : ℝ)) -
        (((d.totMainHi + d.totRemHi + d.totEndHi : ℤ) : ℝ) / (SCALE : ℝ)) := by
    rw [d.hNetEq]; push_cast; ring
  have hmargin : (1 : ℝ) ≤ (c.netMarginLo : ℝ) := by
    exact_mod_cast (show 1 ≤ c.netMarginLo from by have := d.hNetPos; omega)
  have hnet := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hmargin SCALE_real_pos.le) hXV_pos.le
  rw [hnet_cast, sub_mul] at hnet
  dsimp only at hOrd hSwBound
  have hscore : 1 / (SCALE : ℝ) * (modeVolumeX c.mode (N : ℝ) * sieveVolume N Z) ≤
      ordinaryScore c.mode N Z Y - switchedTripleSum c.mode N Z Y -
       (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight c.mode N (N - 1) else 0) := by
    linarith only [hnet, hOrd, hSwBound]
  exact ⟨Z, c.mode, hZ1, fine_logZ_le hchk hlo,
    hscore.trans (Ideal.kfinite_score_le_mass c.mode N Z Y hN_pos hZ1 hZY hNY)⟩

/-- The real logarithmic cover starts at 42.83 including the left endpoint. -/
theorem mass8_fine_log
    (hGRH : CitedPremises.UpstreamGRHPremise) (N : ℕ) (hEven : Even N)
    (hL : (4283 / 100 : ℝ) ≤ Real.log (N : ℝ))
    (hR : Real.log (N : ℝ) ≤ (3685 : ℝ)) :
    ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log (N : ℝ) / (N : ℝ) *
          (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ Ideal.good m then (m : ℝ) else 0) := by
  have hlo : ((4283 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by
    simpa only [Nat.cast_ofNat] using hL
  have hhi : Real.log (N : ℝ) ≤ ((3685 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using hR
  obtain ⟨ch, hch, c, hc, hchk, _, haN, hNb⟩ :=
    exists_valid_cell_of_checkChunkCover (by decide) (by decide)
      cover_42p83_to_3685_valid.2 hlo hhi
  obtain ⟨d⟩ := checkCellCert_extract hchk
  obtain ⟨grid, hfg, hGrid, ⟨hProg⟩⟩ :=
    ordinary_all18_hyp hGRH (bins18Valid_of_grh hGRH) foldedHeadProf18_valid
      sharedTreeMetaTab_valid ch hch c hc hchk N hEven haN hNb
  have hSw := SwAuditChunks.switched_all18_bound_of_grh hGRH ch hch c hc hchk
      d.totMainHi d.totRemHi d.totEndHi d.hSwitch N hEven haN hNb
  exact cell_mass8_of_ordinary_and_switched hchk hfg d.hSwitch
    hEven haN hNb hGrid hProg hSw

end BuchstabSwitchingK2.FiniteSlabs
