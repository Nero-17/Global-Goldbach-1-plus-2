import BuchstabSwitchingK2.FiniteSlabs.CoarseOrdinarySoundness

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace BuchstabSwitchingK2.FiniteSlabs

variable {gs : CoarseSharedGrids} {trajs : List CoarseDpGridTraj}
    {envTab : CoarseEnvTab} {c : CoarseCellCertDP}

/-- The square-divisor check bounds twice the cutoff index by the ordinary cap. -/
theorem coarseZ_tenth (hok : checkCoarseCellDP gs trajs envTab c = true) :
    10 * (c.zBin * c.step) ≤ 3 * c.a := by
  obtain ⟨u⟩ := unpack_checkCoarseCellDP hok
  have hz : c.zBin * 2 ≤ c.ordCap :=
    (Nat.le_div_iff_mul_le (by decide : 0 < (2 : ℕ))).mp u.hz_le_sq
  calc
    10 * (c.zBin * c.step) = 5 * (c.zBin * 2) * c.step := by ring
    _ ≤ 5 * c.ordCap * c.step :=
      Nat.mul_le_mul_right c.step (Nat.mul_le_mul_left 5 hz)
    _ ≤ 5 * c.ordCap * c.step + 5 * u.gDp.head.thetaCap := Nat.le_add_right _ _
    _ ≤ 3 * c.a := u.hcap_bound

theorem coarseZ_tenth_real (hok : checkCoarseCellDP gs trajs envTab c = true)
    {L : ℝ} (hlo : (c.a : ℝ) ≤ L) :
    10 * ((c.zBin * c.step : ℕ) : ℝ) ≤ 3 * L := by
  calc
    10 * ((c.zBin * c.step : ℕ) : ℝ) ≤ 3 * (c.a : ℝ) := by
      exact_mod_cast coarseZ_tenth hok
    _ ≤ 3 * L := mul_le_mul_of_nonneg_left hlo (by norm_num)

/-- The logarithmic cutoff used by the coarse ordinary and switched budgets. -/
theorem coarse_logZ_le (hok : checkCoarseCellDP gs trajs envTab c = true)
    {N : ℕ} (hlo : (c.a : ℝ) ≤ Real.log (N : ℝ)) :
    Real.log (Real.exp ((c.zBin * c.step : ℕ) : ℝ)) ≤ 3 * Real.log (N : ℝ) / 10 := by
  rw [Real.log_exp, le_div_iff₀ (by norm_num : (0 : ℝ) < 10), mul_comm _ (10 : ℝ)]
  exact coarseZ_tenth_real hok hlo

end BuchstabSwitchingK2.FiniteSlabs
