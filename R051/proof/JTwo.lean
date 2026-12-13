import JChord
import JPriceUnits
import CVirtual

namespace Ideal51

open Ideal OnePlusTwoGRH

theorem two (l r : CellData) (N a b x y t : ℕ) (p : ℝ)
    (hl : Bound l) (hr : Bound r) (hz : r.Z = l.Z) (hy : r.Y = l.Y)
    (hla : l.A ≤ a) (hal : a < l.B) (hrb : r.A ≤ b) (hbr : b < r.B)
    (ha : 0 < a) (han : a ≤ N) (hnb : N ≤ b) (hab : a < b)
    (hpg : 1/1000 < p) (hxn : x ≤ N) (hny : N ≤ y)
    (htx : ((b:ℝ)-x)*(((l.switchNum:ℝ)/l.switchDen)*l.A)*(a:ℝ)^2 +
        ((x:ℝ)-a)*(((r.switchNum:ℝ)/r.switchDen)*r.A)*(b:ℝ)^2 ≤
        (p-1/1000)*((b:ℝ)-a)*(t:ℝ)^2*(3*(x:ℝ)-2*(t:ℝ)))
    (hty : ((b:ℝ)-y)*(((l.switchNum:ℝ)/l.switchDen)*l.A)*(a:ℝ)^2 +
        ((y:ℝ)-a)*(((r.switchNum:ℝ)/r.switchDen)*r.A)*(b:ℝ)^2 ≤
        (p-1/1000)*((b:ℝ)-a)*(t:ℝ)^2*(3*(y:ℝ)-2*(t:ℝ))) :
    T N l.Z l.Y / 2 ≤ normalizer N l.Z * (p - 1/1000) := by
  have hleft := hl N a hla hal
  have hright := hr N b hrb hbr
  rw [virtualT_halves] at hleft
  rw [hz, hy, virtualT_halves] at hright
  have hscale (s u : ℝ) : s/6 * volume N l.Z * u = volume N l.Z / 6 * (u*s) := by ring
  rw [hscale] at hleft hright
  have hnorm : normalizer N l.Z = (N : ℝ) * (volume N l.Z / 6) := by
    unfold normalizer
    ring
  rw [← virtualT_self N l.Z l.Y, virtualT_halves, hnorm]
  exact chord (candidates N l.Z) (fun i => ((N-i : ℕ) : ℝ))
    (fun i => (switchCharge l.Y (N-i) : ℝ) / 2)
    a b N (((l.switchNum : ℝ)/l.switchDen)*l.A)
    (((r.switchNum : ℝ)/r.switchDen)*r.A) p (volume N l.Z / 6) x y t
    (by exact_mod_cast ha) (by exact_mod_cast han) (by exact_mod_cast hnb)
    (by exact_mod_cast hab) (volume_sixth_nonneg N l.Z) hpg
    (Nat.cast_nonneg _) (by exact_mod_cast hxn) (by exact_mod_cast hny)
    (Nat.cast_nonneg _)
    (fun i _ => Nat.cast_nonneg _) (fun i _ => switch_half_nonneg l.Y (N-i))
    hleft hright htx hty

end Ideal51
