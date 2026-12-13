import OnePlusTwoGRH.SharpOrdinaryData

namespace Ideal
open OnePlusTwoGRH

/-- Ordinary estimate at a real candidate scale, preserving the old cube cutoff. -/
def OrdinaryRay (o : OrdinaryParams) (amount : ℕ) : Prop :=
  GRH → ∀ N : ℕ, o.lo ≤ N → N < 4002000000000000000 → Even N → N^2 ≤ o.lo^3 →
    normalizer N o.z * ((amount : ℝ) / 1000000000000) ≤
      S N o.z - D N o.z o.y / 2 - E N o.z o.y o.hi / 2

end Ideal
