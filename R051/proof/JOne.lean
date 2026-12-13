import JPriceUnits
import CVirtual

namespace Ideal51

open Ideal OnePlusTwoGRH

theorem single (l : CellData) (x N : ℕ) (p : ℝ) (hl : Bound l)
    (hlo : l.A ≤ x) (hxn : x ≤ N) (hnb : N < l.B) (hp : 1/1000 < p)
    (ht : ((l.switchNum : ℝ) / l.switchDen) * l.A ≤ (p - 1/1000) * x) :
    T N l.Z l.Y / 2 ≤ normalizer N l.Z * (p - 1/1000) := by
  have h := hl N N (hlo.trans hxn) hnb
  rw [virtualT_self] at h
  have hscale := ht.trans (mul_le_mul_of_nonneg_left
    (show (x : ℝ) ≤ (N : ℝ) by exact_mod_cast hxn) (sub_nonneg.mpr hp.le))
  calc
    _ ≤ _ := h
    _ = (((l.switchNum : ℝ) / l.switchDen) * l.A) * (volume N l.Z / 6) := by ring
    _ ≤ ((p - 1/1000) * N) * (volume N l.Z / 6) :=
      mul_le_mul_of_nonneg_right hscale (volume_sixth_nonneg N l.Z)
    _ = _ := by unfold normalizer; ring

end Ideal51
