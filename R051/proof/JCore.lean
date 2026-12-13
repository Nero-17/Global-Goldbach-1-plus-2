import OnePlusTwoGRH.Release.CellBridge

namespace Joined
open OnePlusTwoGRH

def ceilCube (n a : ℕ) : Bool :=
  decide (0 < a ∧ (a-1)^3 < n ∧ n ≤ a^3)

def price (o : Release.RowBudget) (x u w : ℕ) : ℚ :=
  let v := min o.ordinary.y u
  let j := min o.ordinary.y w
  (o.data.ordinaryNum : ℚ) / o.data.ordinaryDen -
    (215/3 : ℚ) * ((j-v : ℕ) : ℚ) * (1/(v : ℚ)^2 + 2/(x : ℚ))

def test (o l r : Release.RowBudget) (x y t u w : ℕ) : Bool :=
  let z := o.ordinary.z
  let Y := o.ordinary.y
  let a := l.data.B-1
  let b := r.data.B-1
  let p := price o x u w
  let L : ℚ := (l.data.switchNum : ℚ) / l.data.switchDen * l.data.A
  let R : ℚ := (r.data.switchNum : ℚ) / r.data.switchDen * r.data.A
  let cmp := fun (n : ℚ) =>
    decide ((((b : ℚ) - n) * L * (a : ℚ)^2 + (n - a) * R * (b : ℚ)^2) ≤
      (p - 1/1000) * ((b : ℚ) - a) * (t : ℚ)^2 * (3*n-2*(t : ℚ)))
  ceilCube o.ordinary.hi u && ceilCube (y+1) w &&
  decide (2628072000000 ≤ x ∧ x ≤ y ∧ y < 4002000000000000000 ∧
    o.ordinary.lo ≤ x ∧ y^2 ≤ o.ordinary.lo^3 ∧ 19 ≤ z ∧ z ≤ 59 ∧
    z ≤ Y ∧ y < z*Y^3 ∧ o.data.Z = z ∧ o.data.Y = Y ∧
    l.data.Z = z ∧ l.data.Y = Y ∧ r.data.Z = z ∧ r.data.Y = Y ∧
    o.data.ordinaryDen = 1000000000000 ∧ 0 < l.data.switchDen ∧ 0 < r.data.switchDen ∧
    0 < l.data.A ∧ l.data.A ≤ a ∧ 0 < r.data.A ∧ r.data.A ≤ b ∧
    1/1000 < p) &&
  (if t = 0 then decide (l.data.A ≤ x ∧ y ≤ a ∧ L ≤ (p - 1/1000) * x)
   else decide (a < b ∧ a ≤ x ∧ x ≤ t ∧ t ≤ y ∧ y ≤ b ∧ 2*t < 3*x)
     && cmp x && cmp y)

end Joined
