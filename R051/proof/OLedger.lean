import ORay
import OnePlusTwoGRH.Blocks.Group

/- Ordinary estimates on an extended half-line. Adapted for Q248 from
   Change of Basis Project, revision 386c0473, Apache 2.0.
   The old cube cutoff, charge coefficients and numerical checks are retained. -/
namespace Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Blocks
open scoped BigOperators Classical

def RayRun (o : OrdinaryParams) (lo hi : ℕ) (cash : ℚ) (cs : List (ℕ × ℚ)) : Prop :=
  GRH → ∀ N : ℕ, o.lo ≤ N → N < 4002000000000000000 → Even N → N^2 ≤ o.lo^3 →
    (∑ q ∈ chargePrimes lo hi, halfCharge o N q) ≤
      normalizer N o.z * ((cash : ℝ) - refundValue cs N)

theorem RayRun.join {o : OrdinaryParams} {lo mid hi : ℕ} {x y : ℚ} {cs ds : List (ℕ × ℚ)}
    (hl : lo ≤ mid) (hr : mid ≤ hi) (left : RayRun o lo mid x cs) (right : RayRun o mid hi y ds) :
    RayRun o lo hi (x+y) (cs++ds) := by
  intro h N hA hB he hcub
  rw [sum_split _ hl hr]
  refine (add_le_add (left h N hA hB he hcub) (right h N hA hB he hcub)).trans_eq ?_
  simp only [refundValue, List.map_append, List.sum_append, Rat.cast_add]
  ring

theorem RayRun.empty {o : OrdinaryParams} {a b : ℕ} (h : (chargePrimes a b).card = 0) :
    RayRun o a b 0 [] := by
  intro _ N _ _ _ _
  simp [Finset.card_eq_zero.mp h, refundValue]

theorem RayRun.credit {o : OrdinaryParams} {q : ℕ} {cash : ℚ} (hq : q.Prime)
    (paid : RayRun o q (q+1) cash []) : RayRun o q (q+1) cash [(q,cash)] := by
  intro h N hA hB he hcub
  by_cases hd : q ∣ N
  · have hz : chargeWeight N o.z q = 0 := chargeWeight_zero_of_dvd hq (dvd_refl _) hd
    have hz' : chargeWeight N o.z (q^2) = 0 :=
      chargeWeight_zero_of_dvd hq (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)) hd
    have hc : chargePrimes q (q+1) = {q} := by
      ext n
      simp only [chargePrimes, Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · intro hn
        omega
      · rintro rfl
        exact ⟨⟨le_rfl, Nat.lt_succ_self _⟩, hq⟩
    simp [hc,halfCharge,hz,hz',refundValue,hd]
  · simpa [refundValue,hd] using paid h N hA hB he hcub

theorem RayRun.of_lines {o : OrdinaryParams} {a hi k S : ℕ} {f g : Line} {first square : ℚ}
    (ho : o.Valid) (mom : Moments a hi k S)
    (hf : f.total a k S ≤ first) (hg : g.total a k S ≤ square)
    (hh : ∀ {N q}, GRH → o.lo ≤ N → N < 4002000000000000000 → Even N → N^2 ≤ o.lo^3 → q ∈ chargePrimes a hi →
      halfCharge o N q ≤ normalizer N o.z * ((f.atPoint a q : ℝ)+(g.atPoint a q : ℝ))) :
    RayRun o a hi (first+square) [] := by
  intro h N hA hB he hcub
  apply (Finset.sum_le_sum (fun q hq => hh h hA hB he hcub hq)).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Rat.cast_sum,← Rat.cast_sum,
    f.sum_eq,g.sum_eq,mom.1,mom.2]
  simp only [refundValue,List.map_nil,List.sum_nil,sub_zero,Rat.cast_add]
  exact mul_le_mul_of_nonneg_left (add_le_add ((Rat.cast_le (K := ℝ)).mpr hf)
    ((Rat.cast_le (K := ℝ)).mpr hg)) (normalizer_pos (Z := o.z) (by have := ho.lo_min; omega : 0 < N)).le

abbrev RayTicks (o : OrdinaryParams) (a b cash : ℕ) (cs : List (ℕ × ℚ)) :=
  RayRun o a b (ticks cash) cs

theorem joinRayTicks {o : OrdinaryParams} {a mid b x y : ℕ} {cs ds : List (ℕ × ℚ)}
    (hl : a ≤ mid) (hr : mid ≤ b)
    (left : RayTicks o a mid x cs) (right : RayTicks o mid b y ds) :
    RayTicks o a b (x+y) (cs++ds) := by
  unfold RayTicks
  rw [ticks_add]
  exact left.join hl hr right

structure Paid (o : OrdinaryParams) (a b cash : ℕ) (cs : List (ℕ × ℚ)) : Prop where
  bound : RayTicks o a b cash cs

theorem Paid.append {o : OrdinaryParams} {a b c x y : ℕ} {xs ys : List (ℕ × ℚ)}
    (ab : a ≤ b) (bc : b ≤ c) (left : Ideal.Paid o a b x xs) (right : Ideal.Paid o b c y ys) :
    Ideal.Paid o a c (x+y) (xs++ys) :=
  ⟨joinRayTicks (o := o) (a := a) (mid := b) (b := c) (x := x) (y := y) (cs := xs) (ds := ys)
    ab bc left.bound right.bound⟩

end Ideal
