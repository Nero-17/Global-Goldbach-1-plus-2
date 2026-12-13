import VCore

namespace Ideal

open OnePlusTwoGRH OnePlusTwoGRH.Wide
open scoped BigOperators

private theorem virtualTriple_spec {d : CellData} {sw : SwitchSupportData} (cert : sw.Valid d)
    {N p : ℕ} (hmB : N - p < d.B) (hp : p ∈ candidates N d.Z)
    (hs : switchCharge d.Y (N - p) ≠ 0) :
    switchTripleOf (N - p) ∈ generalTriples d sw N ∧
      tripleProduct (switchTripleOf (N - p)) = N - p ∧
      generalFactorWeight d (switchTripleOf (N - p)).1 = switchCharge d.Y (N - p) := by
  obtain ⟨q, r, s, hq, hr, hsp, hZq, hqr, hrs, hYr, hf, hm, _, _, _⟩ :=
    candidate_switch_factors hp (Nat.lt_succ_self N) hs
  have hbig : q * r * s < d.B := by rw [hm]; exact hmB
  have hqb : q ^ 3 < d.B := by
    refine lt_of_le_of_lt ?_ hbig
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left q hqr) (hqr.trans hrs)
  have hqyb : q * d.Y ^ 2 < d.B := by
    refine lt_of_le_of_lt ?_ hbig
    rw [pow_two, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left q hYr) (hYr.trans hrs)
  have heq : switchTripleOf (N - p) = (q, r, s) := by simp [switchTripleOf, hf]
  rw [heq]
  change (q, r, s) ∈ generalTriples d sw N ∧ q * r * s = N - p ∧ generalFactorWeight d q = switchCharge d.Y (N - p)
  have hlim : sw.qMin*d.Y*s < d.B := by
    refine (Nat.mul_le_mul_right s (Nat.mul_le_mul (cert.primeFloor q hq hZq) hYr)).trans_lt ?_
    exact hbig
  have hsc := cert.factorCap_le_of_product hlim
  have hrc := hrs.trans hsc
  have hpInfo := Finset.mem_filter.mp hp
  have hprange := Finset.mem_Ico.mp hpInfo.1
  have hPlt := hprange.2
  have hp0 := hpInfo.2.1.pos
  refine ⟨?_, hm, ?_⟩
  · simp only [generalTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨hZq, cert.qCap_le_of_product hqb hqyb⟩, ⟨⟨hYr, hrc⟩, ⟨hYr.trans hrs, hsc⟩⟩⟩, hq, hr, hsp, hqr, hrs, ?_, ?_⟩
    · change q * r * s < N
      omega
    · intro ℓ hℓ hd
      obtain ⟨hℓp, hℓZ⟩ := cert.wheelPrime ℓ hℓ
      have hpn : N - tripleProduct (q, r, s) = p := by
        change N - (q * r * s) = p
        rw [hm, Nat.sub_sub_self hPlt.le]
      rw [hpn] at hd
      have he := (Nat.prime_dvd_prime_iff_eq hℓp hpInfo.2.1).mp hd
      omega
  · exact (switchCharge_value hf hYr).symm

theorem v_le {d : CellData} {sw : SwitchSupportData} (support : sw.Valid d)
    (N S : ℕ) (hi : S < d.B) :
    virtualT N S d.Z d.Y ≤ ∑ t ∈ vTriples d sw N S, generalTripleTerm d S t := by
  let live := (candidates N d.Z).filter (fun p => switchCharge d.Y (N - p) ≠ 0 ∧ N - p < S)
  let encode := fun p : ℕ => switchTripleOf (N - p)
  have hall (p : ℕ) (hp : p ∈ live) :=
    virtualTriple_spec support (p := p) (N := N) ((Finset.mem_filter.mp hp).2.2.trans hi)
      (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2.1
  have htrim : virtualT N S d.Z d.Y =
      ∑ p ∈ live, weight S (S - (N - p)) * (switchCharge d.Y (N - p) : ℝ) := by
    rw [virtualT, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : switchCharge d.Y (N - p) = 0
    · simp [hp]
    by_cases hl : N - p < S
    · simp [hp, hl]
    · have hz : S - (N - p) = 0 := Nat.sub_eq_zero_of_le (le_of_not_gt hl)
      simp [hl, hz, weight]
  have hsub : live.image encode ⊆ vTriples d sw N S := by
    refine Finset.image_subset_iff.mpr ?_
    intro p hp
    refine Finset.mem_filter.mpr ⟨(hall p hp).1, ?_⟩
    change tripleProduct (switchTripleOf (N - p)) < S
    rw [(hall p hp).2.1]
    exact (Finset.mem_filter.mp hp).2.2
  have hinj : ∀ a ∈ live, ∀ b ∈ live, encode a = encode b → a = b := by
    intro a ha b hb he
    have haN := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
    have hbN := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1).2
    have he' := congrArg tripleProduct he
    change tripleProduct (switchTripleOf (N - a)) = tripleProduct (switchTripleOf (N - b)) at he'
    rw [(hall a ha).2.1, (hall b hb).2.1] at he'
    omega
  calc
    _ = ∑ p ∈ live, generalTripleTerm d S (encode p) := by
      rw [htrim]
      apply Finset.sum_congr rfl
      intro p hp
      unfold generalTripleTerm encode
      rw [(hall p hp).2.1, (hall p hp).2.2]
    _ = ∑ t ∈ live.image encode, generalTripleTerm d S t := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ =>
      mul_nonneg (weight_nonneg' _ _) (Nat.cast_nonneg _))

end Ideal

