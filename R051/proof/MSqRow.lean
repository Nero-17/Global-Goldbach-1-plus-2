import WDefs
import FiniteG2From3.Richert
import SqCap

namespace Ideal

open FiniteG3 FiniteG2From3

theorem good_of_short_nonsquare {m : ℕ} (lower : 2 ≤ m)
    (count : m.primeFactorsList.length ≤ 2) (nonsquare : ∀ q : ℕ, m ≠ q^2) :
    good m := by
  have product := Nat.prod_primeFactorsList (n := m) (by omega)
  have primes : ∀ q ∈ m.primeFactorsList, Nat.Prime q :=
    fun _ member => Nat.prime_of_mem_primeFactorsList member
  generalize factors : m.primeFactorsList = l at product primes count
  cases l with
  | nil =>
    simp at product
    omega
  | cons q rest =>
    have hq := primes q (by simp)
    cases rest with
    | nil =>
      simp only [List.prod_cons, List.prod_nil, mul_one] at product
      exact Or.inl (product ▸ hq)
    | cons r tail =>
      have hr := primes r (by simp)
      cases tail with
      | nil =>
        simp only [List.prod_cons, List.prod_nil, mul_one] at product
        rcases lt_trichotomy q r with hqr | same | hrq
        · exact Or.inr ⟨q, r, hq, hr, hqr, product.symm⟩
        · subst r
          exact False.elim (nonsquare q (by simpa only [pow_two] using product.symm))
        · exact Or.inr ⟨r, q, hr, hq, hrq, product.symm.trans (Nat.mul_comm q r)⟩
      | cons _ _ => simp at count

private theorem low_filter {s : Finset ℕ} {k : ℕ} (charge : ℕ → ℕ)
    (hk : k ∈ s.filter (fun i => charge i < threshold)) : charge k < threshold :=
  (Finset.mem_filter.mp hk).2

theorem positiveRowStrict {bits b cost cnt : ℕ}
    (hbMin : 17 ≤ b) (hbMax : b ≤ 181)
    (primeBits : ∀ k ∈ indices bits tableWidth, (candidate b k).Prime)
    (hcount : (indices bits tableWidth).card = cnt)
    (budget : BudgetOn bits tableWidth b 17 weightEnd cost)
    (margin : cost + threshold * 448 < threshold * cnt)
    {n : ℕ} (hn : rowStart tableWidth ≤ n) (hN : n ≤ 2677530181760)
    (hwheel : ((n % 30030 + 30030 - b) % 30030).Coprime 30030) :
    (∃ p : ℕ, p.Prime ∧ p ≤ 174173970151 ∧ 2 ≤ n - p ∧ good (n - p)) := by
  classical
  have hbelow (k : ℕ) (hk : k ∈ indices bits tableWidth) : candidate b k + 2 ≤ n :=
    candidate_below hbMax hn (mem_indices.mp hk).1
  have ht := budget n (fun k hk => (Nat.le_add_right _ _).trans (hbelow k hk))
  rw [← sum_richert_eq] at ht
  let cheap := (indices bits tableWidth).filter fun k =>
    richertCharge (n - candidate b k) endpoint 17 weightEnd FiniteG3.weight < threshold
  have hsub : cheap ⊆ indices bits tableWidth := Finset.filter_subset _ _
  have many : 448 < cheap.card := by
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
    change cost + 628 * 448 < 628 * cnt at margin
    omega
  have good : ∃ k ∈ cheap, ∀ q : ℕ, n - candidate b k ≠ q^2 := by
    by_contra! all
    have hle : ∀ k ∈ cheap, b + 30030*k ≤ n := by
      intro k hk
      exact Nat.le_trans (Nat.le_add_right _ 2) (hbelow k (hsub hk))
    have hw : ∀ k ∈ cheap, k < 5800000 :=
      fun k hk => (mem_indices.mp (hsub hk)).1
    exact many.not_ge (Q248Pilot.square_count (b := b) cheap hN hle hw all)
  obtain ⟨k, hk, ns⟩ := good
  have hp := hsub hk
  have hpn := hbelow k hp
  have hpMin : 17 ≤ candidate b k := hbMin.trans (Nat.le_add_right _ _)
  have small : 2 ≤ n - candidate b k := by omega
  have cap : n - candidate b k ≤ 2677530181743 := by omega
  have hb : b < 30030 := Nat.lt_of_le_of_lt hbMax (by decide : 181 < 30030)
  have below : candidate b k ≤ n := Nat.le_trans (Nat.le_add_right _ 2) hpn
  have rough : ∀ q : ℕ, q.Prime → q ∣ n - candidate b k → 17 ≤ q :=
    candidate_rough (n := n) (b := b) (k := k) hb below hwheel
  have low : richertCharge (n - candidate b k) endpoint 17 weightEnd FiniteG3.weight < threshold :=
    low_filter (s := indices bits tableWidth) (k := k)
      (fun i => richertCharge (n - candidate b i) endpoint 17 weightEnd FiniteG3.weight) hk
  have hkMax : k < 5800000 := (mem_indices.mp hp).1
  have primeBound : candidate b k ≤ 174173970151 := by
    change b + 30030 * k ≤ 174173970151
    omega
  exact ⟨candidate b k, primeBits k hp, primeBound, small,
    good_of_short_nonsquare small
      (richertCapTwo (m := n - candidate b k) small cap rough low) ns⟩

end Ideal

