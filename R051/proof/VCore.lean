import OnePlusTwoGRH.Wide.CellSwitch

namespace Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Wide
open scoped BigOperators Classical

/-- The summation set and divisibility tests use N. Only the price uses S. -/
noncomputable def virtualT (N S Z Y : ℕ) : ℝ :=
  ∑ p ∈ candidates N Z, weight S (S - (N-p)) * (switchCharge Y (N-p) : ℝ)

def VirtualBound (d : CellData) : Prop :=
  ∀ N S : ℕ, d.A ≤ S → S < d.B →
    virtualT N S d.Z d.Y / 2 ≤ (S : ℝ)/6 * volume N d.Z * ((d.switchNum : ℝ) / d.switchDen)

noncomputable def vTriples (d : CellData) (sw : SwitchSupportData) (N S : ℕ) : Finset Triple :=
  (generalTriples d sw N).filter (fun t => tripleProduct t < S)

noncomputable def vRow (row : PriceRow) (d : CellData) (sw : SwitchSupportData)
    (N S : ℕ) : Finset Triple :=
  (vTriples d sw N S).filter row.inside

/-- The pricing lemma can use the empty wheel. All real wheel tests were
already made in the source set and remain in force for counting. -/
theorem v_mem {d : CellData} {sw : SwitchSupportData} {N S : ℕ} {t : Triple}
    (ht : t ∈ vTriples d sw N S) :
    t ∈ generalTriples d {sw with wheel := []} S := by
  obtain ⟨hreal, hs⟩ := Finset.mem_filter.mp ht
  obtain ⟨dom,hq,hr,hp,hqr,hrs,_,_⟩ := Finset.mem_filter.mp hreal
  exact Finset.mem_filter.mpr ⟨dom,hq,hr,hp,hqr,hrs,hs,by simp⟩

/-- Geometric covers only require an upper bound on their dummy index.
The index m+1 works for every wheel because the residual integer is 1. -/
theorem v_cover {d : CellData} {sw : SwitchSupportData} {N S : ℕ} {t : Triple}
    (support : sw.Valid d) (hs : S < d.B) (ht : t ∈ vTriples d sw N S) :
    ∃ M < d.B, t ∈ generalTriples d sw M := by
  obtain ⟨hreal,hprod⟩ := Finset.mem_filter.mp ht
  obtain ⟨dom,hq,hr,hp,hqr,hrs,_,_⟩ := Finset.mem_filter.mp hreal
  refine ⟨tripleProduct t + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hprod) hs, ?_⟩
  refine Finset.mem_filter.mpr ⟨dom,hq,hr,hp,hqr,hrs,Nat.lt_succ_self _,?_⟩
  intro p hmem hdiv
  have hp1 : p ∣ 1 := by simpa using hdiv
  exact (support.wheelPrime p hmem).1.ne_one (Nat.dvd_one.mp hp1)

theorem virtualT_self (N Z Y : ℕ) : virtualT N N Z Y = T N Z Y := by
  unfold virtualT T
  apply Finset.sum_congr rfl
  intro p hp
  have h := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2
  rw [Nat.sub_sub_self h.le]

end Ideal
