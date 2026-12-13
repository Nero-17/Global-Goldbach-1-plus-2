import BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs

private theorem fine_passed_guard {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then false else b) = true) : ¬ P ∧ b = true := by
  by_cases hp : P
  · simp [hp] at h
  · exact ⟨hp, by simpa [hp] using h⟩

/-- The fifth rejection test in K2's fine verifier bounds the ordinary sieve level. -/
private theorem fine_ordinary_cap {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true) :
    5 * c.ordCap * c.aDen ≤ 3 * c.aNum * c.stepInv := by
  unfold checkCellCert at hchk
  obtain ⟨_, hchk⟩ := fine_passed_guard hchk
  obtain ⟨_, hchk⟩ := fine_passed_guard hchk
  obtain ⟨_, hchk⟩ := fine_passed_guard hchk
  obtain ⟨_, hchk⟩ := fine_passed_guard hchk
  exact le_of_not_gt (fine_passed_guard hchk).1

/-- Every certified fine cell has log Z at most three tenths of log N. -/
theorem fine_logZ_le {grids : SharedPrimeGrids} {heads : SharedFoldedHeads}
    {dpTab : DpRowTab} {envTab : EnvTab} {qrTab : QrTab} {c : FiniteCellCert} {N : ℕ}
    (hchk : checkCellCert grids heads dpTab envTab qrTab c = true)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ)) :
    Real.log (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))) ≤ 3 * Real.log (N : ℝ) / 10 := by
  obtain ⟨d⟩ := checkCellCert_extract hchk
  have hcut : 10 * c.zBin ≤ 5 * c.ordCap := by
    have := d.hSqCut
    omega
  have hnat := (Nat.mul_le_mul_right c.aDen hcut).trans (fine_ordinary_cap hchk)
  have hsi : (0 : ℝ) < (c.stepInv : ℝ) := Nat.cast_pos.mpr d.hstepInv
  have hden : (0 : ℝ) < (c.aDen : ℝ) := Nat.cast_pos.mpr d.haDen
  have hdiv : 10 * (c.zBin : ℝ) / (c.stepInv : ℝ) ≤
      3 * (c.aNum : ℝ) / (c.aDen : ℝ) := by
    rw [div_le_div_iff₀ hsi hden]
    exact_mod_cast hnat
  rw [Real.log_exp]
  simp only [mul_div_assoc] at hdiv
  linarith only [hdiv, hlo]

end BuchstabSwitchingK2.FiniteSlabs
