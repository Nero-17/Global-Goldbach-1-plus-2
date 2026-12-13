import MSqRow
import SqAdapter

namespace Ideal
open scoped Classical

/-- Complements in the full wheel rows which can pay for the prefix. -/
noncomputable def prefix51_candidates (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun m => (n - m).Prime ∧ good m ∧ n ≤ 30 * m

theorem mem_prefix51_candidates {n m : ℕ} :
    m ∈ prefix51_candidates n ↔
      m ∈ Finset.Icc 2 n ∧ (n - m).Prime ∧ good m ∧ n ≤ 30 * m := by
  unfold prefix51_candidates
  exact Finset.mem_filter

open FiniteG3 FiniteG2From3

private theorem prefix51_low_filter {s : Finset ℕ} {k : ℕ} (charge : ℕ → ℕ)
    (hk : k ∈ s.filter (fun i => charge i < threshold)) : charge k < threshold :=
  (Finset.mem_filter.mp hk).2

set_option maxHeartbeats 800000 in
private theorem prefix51_count_row {bits b cost cnt : ℕ}
    (hbMin : 17 ≤ b) (hbMax : b ≤ 181)
    (primeBits : ∀ k ∈ indices bits tableWidth, (candidate b k).Prime)
    (hcount : (indices bits tableWidth).card = cnt)
    (budget : BudgetOn bits tableWidth b 17 weightEnd cost)
    (margin : cost + threshold * 907 < threshold * cnt)
    {n : ℕ} (hn : rowStart tableWidth ≤ n) (hlo : 180456514560 < n) (hN : n ≤ 2677530181760)
    (hwheel : ((n % 30030 + 30030 - b) % 30030).Coprime 30030) :
    460 ≤ (prefix51_candidates n).card := by
  classical
  have hbelow (k : ℕ) (hk : k ∈ indices bits tableWidth) : candidate b k + 2 ≤ n :=
    candidate_below hbMax hn (mem_indices.mp hk).1
  have ht := budget n (fun k hk => (Nat.le_add_right _ _).trans (hbelow k hk))
  rw [← sum_richert_eq] at ht
  let cheap := (indices bits tableWidth).filter fun k =>
    richertCharge (n - candidate b k) endpoint 17 weightEnd FiniteG3.weight < threshold
  have hsub : cheap ⊆ indices bits tableWidth := Finset.filter_subset _ _
  have many : 907 < cheap.card := by
    have paid : threshold * (cnt - cheap.card) ≤ cost := by
      calc
        _ = ∑ _k ∈ indices bits tableWidth \ cheap, threshold := by
          simp [Finset.card_sdiff_of_subset hsub, hcount, Nat.mul_comm]
        _ ≤ ∑ k ∈ indices bits tableWidth \ cheap,
            richertCharge (n - candidate b k) endpoint 17 weightEnd FiniteG3.weight := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hi, hncheap⟩ := Finset.mem_sdiff.mp hk
          exact le_of_not_gt (fun low => hncheap (Finset.mem_filter.mpr ⟨hi, low⟩))
        _ ≤ ∑ k ∈ indices bits tableWidth,
            richertCharge (n - candidate b k) endpoint 17 weightEnd FiniteG3.weight :=
          Finset.sum_le_sum_of_subset (fun _ hk => (Finset.mem_sdiff.mp hk).1)
        _ ≤ cost := ht
    change 628 * (cnt - cheap.card) ≤ cost at paid
    change cost + 628 * 907 < 628 * cnt at margin
    omega
  let squares := cheap.filter fun k => ∃ q : ℕ, n - candidate b k = q ^ 2
  have sqsub : squares ⊆ cheap := Finset.filter_subset _ _
  have sqbound : squares.card ≤ 448 := by
    apply Q248Pilot.square_count (b := b) squares hN
    · intro k hk
      exact Nat.le_trans (Nat.le_add_right _ 2) (hbelow k (hsub (sqsub hk)))
    · intro k hk
      exact (mem_indices.mp (hsub (sqsub hk))).1
    · intro k hk
      exact (Finset.mem_filter.mp hk).2
  have survivors : 460 ≤ (cheap \ squares).card := by
    rw [Finset.card_sdiff_of_subset sqsub]
    omega
  apply survivors.trans
  apply Finset.card_le_card_of_injOn (fun k => n - candidate b k)
  · intro k hk
    obtain ⟨hc, hnotsq⟩ := Finset.mem_sdiff.mp hk
    have ns : ∀ q : ℕ, n - candidate b k ≠ q ^ 2 :=
      fun q hq => hnotsq (Finset.mem_filter.mpr ⟨hc, q, hq⟩)
    have hp := hsub hc
    have hpn := hbelow k hp
    have hpMin : 17 ≤ candidate b k := hbMin.trans (Nat.le_add_right _ _)
    have small : 2 ≤ n - candidate b k := by omega
    have cap : n - candidate b k ≤ 2677530181743 := by omega
    have hb : b < 30030 := Nat.lt_of_le_of_lt hbMax (by decide : 181 < 30030)
    have below : candidate b k ≤ n := Nat.le_trans (Nat.le_add_right _ 2) hpn
    have rough : ∀ q : ℕ, q.Prime → q ∣ n - candidate b k → 17 ≤ q :=
      candidate_rough (n := n) (b := b) (k := k) hb below hwheel
    have low : richertCharge (n - candidate b k) endpoint 17 weightEnd FiniteG3.weight < threshold :=
      prefix51_low_filter (s := indices bits tableWidth) (k := k)
        (fun i => richertCharge (n - candidate b i) endpoint 17 weightEnd FiniteG3.weight) hc
    have hkMax : k < 5800000 := (mem_indices.mp hp).1
    have primeBound : candidate b k ≤ 174173970151 := by
      change b + 30030 * k ≤ 174173970151
      omega
    refine mem_prefix51_candidates.mpr
      ⟨Finset.mem_Icc.mpr ⟨small, Nat.sub_le _ _⟩, ?_,
       good_of_short_nonsquare small (richertCapTwo small cap rough low) ns, ?_⟩
    · rw [show n - (n - candidate b k) = candidate b k by omega]
      exact primeBits k hp
    · change n ≤ 30 * (n - candidate b k)
      omega
  · intro k hk l hl same
    have hk' := hbelow k (hsub (Finset.mem_sdiff.mp hk).1)
    have hl' := hbelow l (hsub (Finset.mem_sdiff.mp hl).1)
    change b + 30030 * k + 2 ≤ n at hk'
    change b + 30030 * l + 2 ≤ n at hl'
    change n - (b + 30030 * k) = n - (b + 30030 * l) at same
    omega

open Q248Pilot

private theorem prefix51_from_row {b count headCost n : ℕ} (row : WheelRowInput b count headCost)
    (hbMin : 17 ≤ b) (hbMax : b ≤ 181)
    (margin : headCost + 152877435 + threshold * 907 < threshold * count)
    (hn : rowStart tableWidth ≤ n) (hlo : 180456514560 < n) (hN : n ≤ 2677530181760)
    (hwheel : ((n % 30030 + 30030 - b) % 30030).Coprime 30030) :
    460 ≤ (prefix51_candidates n).card := by
  have paid : BudgetOn row.bits tableWidth b 17 weightEnd (headCost + 152877435) :=
    row.head.join (by decide) (by decide) row.tail
  exact prefix51_count_row hbMin hbMax
    (fun i hi => ((row.bitsExact i).mp (mem_indices.mp hi).2).2)
    row.countExact paid margin hn hlo hN hwheel

/-- Every even input beyond the smaller binary table has at least 460 admissible complements. -/
theorem prefix51_wheel_card (rows : WheelInputs) {n : ℕ}
    (hn : 180456514560 < n) (he : Even n) (hN : n ≤ 2677530181760) :
    460 ≤ (prefix51_candidates n).card := by
  have hrow : rowStart tableWidth ≤ n := (show 174173970153 ≤ n by omega)
  obtain ⟨b, hb, hw⟩ := choose_base n he
  simp only [bases, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prefix51_from_row rows.row17 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row19 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row23 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row181 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row29 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row37 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row41 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row43 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row31 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row47 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row53 (by decide) (by decide) (by decide) hrow hn hN hw
  · exact prefix51_from_row rows.row67 (by decide) (by decide) (by decide) hrow hn hN hw

#print axioms prefix51_wheel_card

end Ideal
