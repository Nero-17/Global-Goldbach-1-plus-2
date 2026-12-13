import MCoarseGeom
import MKFinite
import BuchstabSwitchingK2.FiniteSlabs.CoarseLinearBridge

/-!
The mass argument on the coarse plain-linear slabs.
The cover traversal and the four geometry tests are adapted from
Visio-Vanitas/buchstab-switching at 9ec62da6f397948f98a60e16ab9a62d982e5eaa2,
k2/BuchstabSwitchingK2/FiniteSlabs/CoarseLinearBridge.lean.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

/-- Both budgets use the same positive volume. The ordinary budget already
    deducts the possible term with complement one. -/
private theorem mass8CoarseCell {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hEnvSz : envTab.size = envs.length)
    (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {c : CoarseCellCertDP}
    (hRight : c.b ≤ 57600)
    (hZ300 : 300 ≤ c.zBin * c.step)
    (hGridMax : ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hok : checkCoarseCellDP gs trajs envTab c = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (c.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (c.b : ℝ)) :
    ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log (N : ℝ) / (N : ℝ) *
          (∑ m ∈ Finset.Icc 2 N, if (N - m).Prime ∧ Ideal.good m then (m : ℝ) else 0) := by
  obtain ⟨ha3684, _, hzy, _, hzy3, _, _, hnet_gt, _, _, _, ordLo, swHi,
    _, _, _, _, hord, hsw, hnet_eq⟩ := checkCoarseCellDP_unpack hok
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    simp only [Nat.cast_zero, Real.log_zero] at hlo
    have ha_pos : (0 : ℝ) < (c.a : ℝ) := by
      have : 0 < c.a := lt_of_lt_of_le (by decide : 0 < 3684) ha3684
      exact_mod_cast this
    linarith
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  set Z := Real.exp ((c.zBin * c.step : ℕ) : ℝ)
  set Y := Real.exp ((c.yBin * c.step : ℕ) : ℝ)
  have hV_pos : 0 < sieveVolume N Z := sieveVolume_pos_of_even hEven Z
  have hord_bd := coarseOrdLoDP_sound hGRH hGrids hTrajs hGridMax hok hRight hord hEven hlo hhi
  have hsw_bd := coarseSwitchedHiDP_sound hGRH hGrids hTrajs hEnvSz hEnvs hGridMax hok hRight hZ300 hsw hEven hlo hhi
  have hZ1 : 1 ≤ Z := Real.one_le_exp (Nat.cast_nonneg _)
  have hZY : Z ≤ Y :=
    Real.exp_le_exp.mpr (by exact_mod_cast Nat.mul_le_mul_right c.step hzy.le)
  have hNY : (N : ℝ) < Z * Y ^ 3 := by
    have hlog_lt : Real.log (N : ℝ) < ((c.zBin * c.step : ℕ) : ℝ) + 3 * ((c.yBin * c.step : ℕ) : ℝ) := by
      have h1 : (c.b : ℝ) < (((c.zBin + 3 * c.yBin) * c.step : ℕ) : ℝ) := by exact_mod_cast hzy3
      have h2 : (((c.zBin + 3 * c.yBin) * c.step : ℕ) : ℝ) =
          ((c.zBin * c.step : ℕ) : ℝ) + 3 * ((c.yBin * c.step : ℕ) : ℝ) := by push_cast; ring
      linarith only [hhi, h1, h2]
    have hexp_eq : Z * Y ^ 3 = Real.exp (((c.zBin * c.step : ℕ) : ℝ) + 3 * ((c.yBin * c.step : ℕ) : ℝ)) := by
      dsimp only [Z, Y]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
    rw [hexp_eq, ← Real.exp_log hNR]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hS := SCALE_real_pos
  have hmargin : 1 / (SCALE : ℝ) ≤ (ordLo : ℝ) / (SCALE : ℝ) - (swHi : ℝ) / (SCALE : ℝ) := by
    rw [← sub_div]
    have hsub_cast : (ordLo : ℝ) - (swHi : ℝ) = (c.netMarginLo : ℝ) := by
      rw [hnet_eq]; push_cast; rfl
    rw [hsub_cast]
    apply div_le_div_of_nonneg_right _ hS.le
    have hone : 1 ≤ c.netMarginLo := by omega
    exact_mod_cast hone
  have hvolume : 0 < modeVolumeX .linear (N : ℝ) * sieveVolume N Z :=
    mul_pos (modeVolumeX_pos .linear hNR) hV_pos
  have hbound := mul_le_mul_of_nonneg_right hmargin hvolume.le
  rw [sub_mul] at hbound
  have hgap :
      1 / (SCALE : ℝ) * (modeVolumeX .linear (N : ℝ) * sieveVolume N Z) ≤
        ordinaryScore .linear N Z Y - switchedTripleSum .linear N Z Y -
          (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight .linear N (N - 1) else 0) := by
    linarith only [hord_bd, hsw_bd, hbound]
  exact ⟨Z, .linear, hZ1, coarse_logZ_le hok hlo, hgap.trans
    (Ideal.kfinite_score_le_mass .linear N Z Y hN_pos hZ1 hZY hNY)⟩

/- Each block checks only the right endpoint, the lower cutoff and the
    two permitted grid widths. The cover proof supplies all other checks. -/
private def mass8CoarseMaxBin : Nat → Nat
  | 2 => 3212
  | 4 => 3208
  | 8 => 3208
  | 16 => 3208
  | 32 => 1808
  | _ => 0

private theorem mass8CoarseMaxBin_eq :
    ∀ gr ∈ coarseSharedGrids.grids, mass8CoarseMaxBin gr.step = gr.maxBin := by
  intro gr hgr
  simp only [coarseSharedGrids, List.mem_cons, List.not_mem_nil, or_false] at hgr
  rcases hgr with rfl | rfl | rfl | rfl | rfl <;> rfl

private def mass8CoarseGeometry (c : CoarseCellCertDP) : Bool :=
  Nat.ble c.b 57600 &&
  Nat.ble 300 (c.zBin * c.step) &&
  Nat.ble (3 * c.b) (5 * mass8CoarseMaxBin c.step * c.step) &&
  Nat.ble (3 * c.b) (5 * mass8CoarseMaxBin c.dpStep * c.dpStep)

private theorem mass8CoarseGeometry_spec {c : CoarseCellCertDP}
    (hex : mass8CoarseGeometry c = true) :
    c.b ≤ 57600 ∧
    300 ≤ c.zBin * c.step ∧
    (∀ gr ∈ coarseSharedGrids.grids, gr.step = c.step ∨ gr.step = c.dpStep →
      3 * c.b ≤ 5 * gr.maxBin * gr.step) := by
  unfold mass8CoarseGeometry at hex
  simp only [Bool.and_eq_true, Nat.ble_eq] at hex
  refine ⟨hex.1.1.1, hex.1.1.2, fun gr hgr hstep => ?_⟩
  have hmb := mass8CoarseMaxBin_eq gr hgr
  rw [← hmb]
  rcases hstep with hs | hs <;> rw [hs]
  · exact hex.1.2
  · exact hex.2

private theorem mass8CoarseGeometry_0 : coarseChunk_00.cells.all mass8CoarseGeometry = true := by decide +kernel
private theorem mass8CoarseGeometry_1 : coarseChunk_01.cells.all mass8CoarseGeometry = true := by decide +kernel
private theorem mass8CoarseGeometry_2 : coarseChunk_02.cells.all mass8CoarseGeometry = true := by decide +kernel
private theorem mass8CoarseGeometry_3 : coarseChunk_03.cells.all mass8CoarseGeometry = true := by decide +kernel
private theorem mass8CoarseGeometry_4 : coarseChunk_04.cells.all mass8CoarseGeometry = true := by decide +kernel
private theorem mass8CoarseGeometry_5 : coarseChunk_05.cells.all mass8CoarseGeometry = true := by decide +kernel
private theorem mass8CoarseGeometry_6 : coarseChunk_06.cells.all mass8CoarseGeometry = true := by decide +kernel
private theorem mass8CoarseGeometry_7 : coarseChunk_07.cells.all mass8CoarseGeometry = true := by decide +kernel

private theorem mass8CoarseGeometry_all :
    ∀ ch ∈ coarse3684To57600Chunks, ∀ c ∈ ch.cells,
      c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      (∀ gr ∈ coarseSharedGrids.grids, gr.step = c.step ∨ gr.step = c.dpStep →
        3 * c.b ≤ 5 * gr.maxBin * gr.step) := by
  intro ch hch c hc
  have hch_all : ch.cells.all mass8CoarseGeometry = true := by
    simp only [coarse3684To57600Chunks, List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mass8CoarseGeometry_0
    · exact mass8CoarseGeometry_1
    · exact mass8CoarseGeometry_2
    · exact mass8CoarseGeometry_3
    · exact mass8CoarseGeometry_4
    · exact mass8CoarseGeometry_5
    · exact mass8CoarseGeometry_6
    · exact mass8CoarseGeometry_7
  exact mass8CoarseGeometry_spec (List.all_eq_true.mp hch_all c hc)

private theorem mass8CoarseListLoop {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {envs : List CoarseEnvEntry}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hEnvSz : envTab.size = envs.length)
    (hEnvs : checkCoarseEnvList gs envTab 0 envs = true)
    {right : Nat} (prev : CoarseCellCertDP) (rest : List CoarseCellCertDP)
    (hextra : ∀ c ∈ prev :: rest, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hloop : checkCoarseListDP.loop gs trajs envTab right prev rest = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (prev.a : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (right : ℝ)) :
    ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log (N : ℝ) / (N : ℝ) *
          (∑ m ∈ Finset.Icc 2 N, if (N - m).Prime ∧ Ideal.good m then (m : ℝ) else 0) := by
  induction rest generalizing prev with
  | nil =>
    simp only [checkCoarseListDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨hcell, hbr⟩
    subst hbr
    obtain ⟨hR, hZ, hG⟩ := hextra prev (List.mem_cons_self ..)
    exact mass8CoarseCell hGRH hGrids hTrajs hEnvSz hEnvs hR hZ hG hcell hEven hlo hhi
  | cons nxt tail ih =>
    simp only [checkCoarseListDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨⟨hcell, halign⟩, htail⟩
    by_cases hmid : Real.log (N : ℝ) ≤ (prev.b : ℝ)
    · obtain ⟨hR, hZ, hG⟩ := hextra prev (List.mem_cons_self ..)
      exact mass8CoarseCell hGRH hGrids hTrajs hEnvSz hEnvs hR hZ hG hcell hEven hlo hmid
    · push Not at hmid
      have hnxt_lo : (nxt.a : ℝ) ≤ Real.log (N : ℝ) := by
        rw [← halign]; exact hmid.le
      exact ih nxt (fun c hc => hextra c (List.mem_cons_of_mem prev hc)) htail hnxt_lo

private theorem mass8CoarseChunk {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {ch : CoarseChunkBundleDP}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hextra : ∀ c ∈ ch.cells, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hchunk : checkCoarseChunkDP gs trajs ch = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (ch.left : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (ch.right : ℝ)) :
    ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log (N : ℝ) / (N : ℝ) *
          (∑ m ∈ Finset.Icc 2 N, if (N - m).Prime ∧ Ideal.good m then (m : ℝ) else 0) := by
  unfold checkCoarseChunkDP at hchunk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchunk
  rcases hchunk with ⟨⟨hEnvSz, hEnvs⟩, hvalid⟩
  cases hcells : ch.cells with
  | nil => simp [hcells, checkCoarseListDP] at hvalid
  | cons c₀ rest =>
    rw [hcells] at hvalid hextra
    simp only [checkCoarseListDP, Bool.and_eq_true, beq_iff_eq] at hvalid
    rcases hvalid with ⟨hal, hloop⟩
    rw [← hal] at hlo
    exact mass8CoarseListLoop hGRH hGrids hTrajs hEnvSz hEnvs c₀ rest hextra hloop hEven hlo hhi

private theorem mass8CoarseChunkLoop {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    {right : Nat} (prev : CoarseChunkBundleDP) (rest : List CoarseChunkBundleDP)
    (hextra : ∀ ch ∈ prev :: rest, ∀ c ∈ ch.cells, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hloop : checkCoarseChunkCoverDP.loop gs trajs right prev rest = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (prev.left : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (right : ℝ)) :
    ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log (N : ℝ) / (N : ℝ) *
          (∑ m ∈ Finset.Icc 2 N, if (N - m).Prime ∧ Ideal.good m then (m : ℝ) else 0) := by
  induction rest generalizing prev with
  | nil =>
    simp only [checkCoarseChunkCoverDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨hb, hbr⟩
    subst hbr
    exact mass8CoarseChunk hGRH hGrids hTrajs
      (hextra prev (List.mem_cons_self ..)) hb hEven hlo hhi
  | cons nxt tail ih =>
    simp only [checkCoarseChunkCoverDP.loop, Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨⟨hb, halign⟩, htail⟩
    by_cases hmid : Real.log (N : ℝ) ≤ (prev.right : ℝ)
    · exact mass8CoarseChunk hGRH hGrids hTrajs
        (hextra prev (List.mem_cons_self ..)) hb hEven hlo hmid
    · push Not at hmid
      have hnxt_lo : (nxt.left : ℝ) ≤ Real.log (N : ℝ) := by
        rw [← halign]; exact hmid.le
      exact ih nxt (fun ch hch => hextra ch (List.mem_cons_of_mem prev hch)) htail hnxt_lo

private theorem mass8CoarseCover {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {left right : Nat} {chunks : List CoarseChunkBundleDP}
    (hGRH : CitedPremises.UpstreamGRHPremise)
    (hGrids : checkCoarseSharedGrids gs = true)
    (hTrajs : ∀ t ∈ trajs, CoarseDpGridTrajValid gs t)
    (hextra : ∀ ch ∈ chunks, ∀ c ∈ ch.cells, c.b ≤ 57600 ∧ 300 ≤ c.zBin * c.step ∧
      ∀ gr ∈ gs.grids, gr.step = c.step ∨ gr.step = c.dpStep → 3 * c.b ≤ 5 * gr.maxBin * gr.step)
    (hcover : checkCoarseChunkCoverDP gs trajs left right chunks = true)
    {N : ℕ} (hEven : Even N)
    (hlo : (left : ℝ) ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ (right : ℝ)) :
    ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log (N : ℝ) / (N : ℝ) *
          (∑ m ∈ Finset.Icc 2 N, if (N - m).Prime ∧ Ideal.good m then (m : ℝ) else 0) := by
  cases chunks with
  | nil => simp [checkCoarseChunkCoverDP] at hcover
  | cons ch₀ rest =>
    simp only [checkCoarseChunkCoverDP, Bool.and_eq_true, beq_iff_eq] at hcover
    rcases hcover with ⟨hal, hloop⟩
    subst hal
    exact mass8CoarseChunkLoop hGRH hGrids hTrajs ch₀ rest hextra hloop hEven hlo hhi

theorem mass8_coarse_log
    (hGRH : CitedPremises.UpstreamGRHPremise) (N : ℕ)
    (hlo : 3684 ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ 57600) (hEven : Even N) :
    ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log (N : ℝ) / (N : ℝ) *
          (∑ m ∈ Finset.Icc 2 N, if (N - m).Prime ∧ Ideal.good m then (m : ℝ) else 0) := by
  have hleft : ((3684 : ℕ) : ℝ) ≤ Real.log (N : ℝ) := by simpa only [Nat.cast_ofNat] using hlo
  have hright : Real.log (N : ℝ) ≤ ((57600 : ℕ) : ℝ) := by simpa only [Nat.cast_ofNat] using hhi
  exact mass8CoarseCover hGRH coarse_shared_grids_valid coarseDpTrajs_valid
    mass8CoarseGeometry_all coarse_3684_to_57600_cover_valid hEven hleft hright

theorem mass8_coarse
    (hGRH : CitedPremises.UpstreamGRHPremise) (N : ℕ)
    (hlo : 10 ^ 1600 ≤ N) (hhi : N ≤ 10 ^ 25000) (hEven : Even N) :
    ∃ (Z : ℝ) (mode : WeightMode), 1 ≤ Z ∧ Real.log Z ≤ 3 * Real.log (N : ℝ) / 10 ∧
      1 / (SCALE : ℝ) * (modeVolumeX mode (N : ℝ) * sieveVolume N Z) ≤
        Real.log (N : ℝ) / (N : ℝ) *
          (∑ m ∈ Finset.Icc 2 N, if (N - m).Prime ∧ Ideal.good m then (m : ℝ) else 0) :=
  mass8_coarse_log hGRH N (log_ge_3684_of_ge_1e1600 hlo)
    (log_le_57600_of_le_1e25000 hhi) hEven

#print axioms mass8_coarse

end BuchstabSwitchingK2.FiniteSlabs

