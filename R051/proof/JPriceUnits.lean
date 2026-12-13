import VCore
import OnePlusTwoGRH.Hybrid.LowLedger

/- Adapted from OnePlusTwoGRH.Hybrid.switching_of_units at 386c0473. -/
namespace Ideal51

open Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Wide OnePlusTwoGRH.Hybrid
open scoped BigOperators Classical

/-- The price parameter ranges over the cell. The budget uses its fixed left endpoint. -/
def Bound (d : CellData) : Prop :=
  ∀ N S : ℕ, d.A ≤ S → S < d.B →
    virtualT N S d.Z d.Y / 2 ≤ (d.A : ℝ)/6 * volume N d.Z * ((d.switchNum : ℝ)/d.switchDen)

/-- Prices use S, whereas all wheel contributions are computed at N. -/
theorem j_units {d : CellData} {N S : ℕ} (_hA : 0 < d.A) (_ha : d.A ≤ S)
    {units : ℚ} (h : virtualT N S d.Z d.Y ≤ (volume N d.Z / fullHeadVolume d.Z) * (units : ℝ))
    (cap : 3 * units ≤ ((d.A : ℚ) * wheelVolumeQ (ordinaryAxes d.Z)) *
      ((d.switchNum : ℚ)/d.switchDen)) :
    virtualT N S d.Z d.Y / 2 ≤ (d.A : ℝ)/6 * volume N d.Z * ((d.switchNum : ℝ)/d.switchDen) := by
  have hv := fullHeadVolume_pos d.Z
  have v := (one_le_div hv).mp (head_ratio_ge_one N d.Z)
  have hp : (3 : ℝ) * (units : ℝ) ≤ ((d.A : ℝ)*fullHeadVolume d.Z) *
      ((d.switchNum : ℝ)/d.switchDen) := by
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast, wheelVolumeQ_cast,
      wheelVolume, fullHeadVolume] using (Rat.cast_le (K := ℝ)).mpr cap
  have hu : (units : ℝ) / (2 * fullHeadVolume d.Z) ≤
      (d.A : ℝ)/6 * ((d.switchNum : ℝ)/d.switchDen) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hp]
  calc
    _ ≤ (volume N d.Z / fullHeadVolume d.Z) * (units : ℝ) / 2 := div_le_div_of_nonneg_right h (by norm_num)
    _ = volume N d.Z * ((units : ℝ) / (2 * fullHeadVolume d.Z)) := by ring
    _ ≤ volume N d.Z * ((d.A : ℝ) / 6 * ((d.switchNum : ℝ)/d.switchDen)) :=
      mul_le_mul_of_nonneg_left hu (hv.le.trans v)
    _ = _ := by ring

end Ideal51
