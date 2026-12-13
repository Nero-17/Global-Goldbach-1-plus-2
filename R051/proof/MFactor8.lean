import Mathlib

open Finset
namespace Ideal

/- The finite double sum is adapted from R050/FFactorial.lean.
   Using 8M instead of M leaves at most M in each division remainder. -/

private theorem factor8_divisor_log (n : ℕ) (hn : 1 ≤ n) (T : Finset ℕ)
    (hT : ∀ p ∈ T, Nat.Prime p ∧ p ∣ n) :
    (∑ p ∈ T, Real.log (p : ℝ)) ≤ Real.log (n : ℝ) := by
  have hd : (∏ p ∈ T, p) ∣ n := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p U hp ih =>
      have hp' := hT p (mem_insert_self p U)
      have hu : ∀ q ∈ U, Nat.Prime q ∧ q ∣ n :=
        fun q hq => hT q (mem_insert_of_mem hq)
      have hnot (V : Finset ℕ) (hv : V ⊆ U) : ¬p ∣ ∏ q ∈ V, q := by
        induction V using Finset.induction_on with
        | empty => simpa using hp'.1.not_dvd_one
        | @insert q V hq ihv =>
          rw [prod_insert hq]
          intro h
          rcases hp'.1.dvd_mul.mp h with h1 | h2
          · have hqu := hv (mem_insert_self q V)
            have he := (Nat.prime_dvd_prime_iff_eq hp'.1 (hu q hqu).1).mp h1
            exact hp (he.symm ▸ hqu)
          · exact ihv (fun _ hm => hv (mem_insert_of_mem hm)) h2
      rw [prod_insert hp]
      exact (hp'.1.coprime_iff_not_dvd.mpr (hnot U (by exact fun _ h => h))).mul_dvd_of_dvd_of_dvd
        hp'.2 (ih hu)
  have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hT p hp).1.pos
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hpos : (0 : ℝ) < ((∏ p ∈ T, p : ℕ) : ℝ))
    (Nat.cast_le.mpr (Nat.le_of_dvd hn hd) : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (n : ℝ))
  rw [Nat.cast_prod, Real.log_prod fun p hp => (Nat.cast_pos.mpr (hT p hp).1.pos).ne'] at hlog
  exact hlog

private theorem factor8_multiples (M q : ℕ) (hq : 0 < q) (hle : q ≤ M) :
    7 * (M : ℝ) ≤ (((Finset.Icc 1 (8 * M)).filter (fun n => q ∣ n)).card : ℝ) *
      ((q : ℝ) + 1) := by
  have hc : (Finset.Icc 1 (8 * M / q)).card ≤
      ((Finset.Icc 1 (8 * M)).filter (fun n => q ∣ n)).card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => q * i)
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hq hi1,
        (Nat.mul_le_mul_left q hi2).trans (by
          rw [Nat.mul_comm]
          exact Nat.div_mul_le_self (8 * M) q)⟩, dvd_mul_right q i⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hq hij
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hdiv : 7 * M ≤ q * (8 * M / q) := by
    have hrem := Nat.mod_add_div (8 * M) q
    have hlt := Nat.mod_lt (8 * M) hq
    omega
  rw [Nat.mul_comm q] at hdiv
  exact_mod_cast hdiv.trans (Nat.mul_le_mul hc (Nat.le_succ q))

theorem factor8_sum_le {M : ℕ} {L : ℝ} (hM : 1 ≤ M) (hL : 42 ≤ L)
    (hlog : Real.log (M : ℝ) ≤ 3 * L / 10) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ q ≤ M) :
    (∑ q ∈ S, Real.log (q : ℝ) / ((q : ℝ) + 1)) ≤ (2 / 5 : ℝ) * L := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  apply le_of_mul_le_mul_left _ (show 0 < 7 * (M : ℝ) by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ q ∈ S, ∑ n ∈ Finset.Icc 1 (8 * M), if q ∣ n then Real.log (q : ℝ) else 0 := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hp, hl⟩ := hS q hq
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) + 1)).mpr
      have hnonneg := Real.log_nonneg (Nat.one_le_cast.mpr hp.one_le : (1 : ℝ) ≤ (q : ℝ))
      exact (mul_le_mul_of_nonneg_right (factor8_multiples M q hp.pos hl) hnonneg).trans_eq
        (by ring)
    _ = ∑ n ∈ Finset.Icc 1 (8 * M), ∑ q ∈ S, if q ∣ n then Real.log (q : ℝ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _n ∈ Finset.Icc 1 (8 * M), Real.log ((8 * M : ℕ) : ℝ) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn1, hn2⟩ := mem_Icc.mp hn
      rw [← Finset.sum_filter]
      refine le_trans (factor8_divisor_log n hn1 _ ?_)
        (Real.log_le_log (Nat.cast_pos.mpr hn1) (Nat.cast_le.mpr hn2))
      intro p hp
      obtain ⟨hps, hpd⟩ := mem_filter.mp hp
      exact ⟨(hS p hps).1, hpd⟩
    _ = 8 * (M : ℝ) * (Real.log 8 + Real.log (M : ℝ)) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul,
        Nat.cast_ofNat, Real.log_mul (by norm_num) hMpos.ne']
    _ ≤ _ := by
      have h8 : Real.log 8 ≤ (21 / 10 : ℝ) := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        norm_num only [Nat.cast_ofNat]
        linarith only [Real.log_two_lt_d9]
      have hbudget : 8 * (Real.log 8 + Real.log (M : ℝ)) ≤ 7 * ((2 / 5 : ℝ) * L) := by
        linarith only [h8, hlog, hL]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_left hbudget hMpos.le

end Ideal

#print axioms Ideal.factor8_sum_le
