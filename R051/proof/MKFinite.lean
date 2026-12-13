import MReindex
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget
import BuchstabSwitchingK2.Core.ShiftedPrimesK2.Sets

/-!
# Distinct factors from a positive finite Chen score

The ordinary score already subtracts the square terms. Keep them through
the choice of a positive summand. The strict gap also pays for the shift 1.
The exchanges of sums follow OrdinaryBudget.chen_pointwise_weighted_ineq
in Visio-Vanitas/buchstab-switching at 9ec62da6f397948f98a60e16ab9a62d982e5eaa2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Ideal
open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs

open scoped BigOperators Classical

noncomputable section


private theorem good_of_shift {N p : ℕ} (h₂ : 2 ≤ N - p)
    (hΩ : omegaMult (N - p) ≤ 2) (hsq : ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ N - p) :
    good (N - p) := by
  have hprod : (N - p).primeFactorsList.prod = N - p :=
    Nat.prod_primeFactorsList (by omega)
  have hlen : (N - p).primeFactorsList.length ≤ 2 := hΩ
  match hL : (N - p).primeFactorsList with
  | [] =>
    rw [hL] at hprod
    simp at hprod
    omega
  | [q] =>
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList
      (show q ∈ (N - p).primeFactorsList by rw [hL]; simp)
    have heq : q = N - p := by rw [hL] at hprod; simpa using hprod
    exact Or.inl (show (N - p).Prime from heq ▸ hq)
  | [q, r] =>
    have hq : q.Prime := Nat.prime_of_mem_primeFactorsList
      (show q ∈ (N - p).primeFactorsList by rw [hL]; simp)
    have hr : r.Prime := Nat.prime_of_mem_primeFactorsList
      (show r ∈ (N - p).primeFactorsList by rw [hL]; simp)
    have heq : q * r = N - p := by rw [hL] at hprod; simpa using hprod
    have hne : q ≠ r := by
      intro same
      exact hsq q hq ⟨1, by simpa [pow_two, same] using heq.symm⟩

    rcases lt_or_gt_of_ne hne with ordered | reversed
    · exact Or.inr ⟨q, r, hq, hr, ordered, heq.symm⟩
    · exact Or.inr ⟨r, q, hr, hq, reversed, by rw [Nat.mul_comm r q]; exact heq.symm⟩
  | _ :: _ :: _ :: _ =>
    simp [hL] at hlen


private def shiftScore (N p : ℕ) (Z Y : ℝ) : ℝ :=
  (1 : ℝ) -
    (1 / 2 : ℝ) * (((mediumPrimesReal N Z Y).filter (fun q => q ∣ N - p)).card : ℝ) -
    (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) -
    (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
    (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0)

private theorem weighted_shiftScore_sum (mode : WeightMode) (N : ℕ) (Z Y : ℝ) :
    (∑ p ∈ sievedPrimesReal N Z, shiftScore N p Z Y * primeShiftWeight mode N p) =
      ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y := by
  unfold shiftScore
  set A := sievedPrimesReal N Z
  set M := mediumPrimesReal N Z Y
  set L := largePrimesReal N Z
  have hcomm_med :
      ∑ p ∈ A, (((M.filter (fun q => q ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
        ∑ q ∈ M, ∑ p ∈ A.filter (fun p => q ∣ N - p), primeShiftWeight mode N p := by
    have hcard : ∀ p ∈ A,
        (((M.filter (fun q => q ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
          ∑ q ∈ M, if q ∣ N - p then primeShiftWeight mode N p else 0 := fun p _ => by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter]
  have hcomm_sq :
      ∑ p ∈ A, (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
        ∑ q ∈ L, ∑ p ∈ A.filter (fun p => q ^ 2 ∣ N - p), primeShiftWeight mode N p := by
    have hcard : ∀ p ∈ A,
        (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) * primeShiftWeight mode N p) =
          ∑ q ∈ L, if q ^ 2 ∣ N - p then primeShiftWeight mode N p else 0 := fun p _ => by
      rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hcard, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_filter]
  have hT1 :
      ∑ p ∈ A, ((if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) =
        ∑ p ∈ A.filter (fun p => oneMediumTriple Z Y (N - p)), primeShiftWeight mode N p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have hT0 :
      ∑ p ∈ A, ((if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) =
        ∑ p ∈ A.filter (fun p => zeroMediumTriple Y (N - p)), primeShiftWeight mode N p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have hexp : ∀ p ∈ A,
      ((1 : ℝ) -
        (1 / 2 : ℝ) * (((M.filter (fun q => q ∣ N - p)).card : ℝ)) -
        (((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) -
        (1 / 2 : ℝ) * (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) -
        (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0)) * primeShiftWeight mode N p =
      primeShiftWeight mode N p -
        (1 / 2 : ℝ) * ((((M.filter (fun q => q ∣ N - p)).card : ℝ)) * primeShiftWeight mode N p) -
        ((((L.filter (fun q => q ^ 2 ∣ N - p)).card : ℝ)) * primeShiftWeight mode N p) -
        (1 / 2 : ℝ) * ((if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) -
        ((if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0) * primeShiftWeight mode N p) := fun p _ => by
    ring
  rw [Finset.sum_congr rfl hexp,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hcomm_med, hcomm_sq, hT1, hT0]
  unfold ordinaryScore switchedTripleSum
  ring

private theorem no_square_of_shiftScore_pos {N p : ℕ} {Z Y : ℝ}
    (hp : p ∈ sievedPrimesReal N Z) (hpos : 0 < shiftScore N p Z Y) :
    ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ N - p := by
  intro q hq hsquare
  simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
  rcases hp with ⟨hpN, hprime, hcoprime, hrough⟩
  have hdiv : q ∣ N - p := dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hsquare
  have hlt : q < N := lt_of_le_of_lt (Nat.le_of_dvd (Nat.sub_pos_of_lt hpN) hdiv)
    (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le p) hpN) hprime.pos)
  have hndiv : ¬ q ∣ N := BuchstabSwitchingK2.not_dvd_of_dvd_sub hpN hprime hcoprime hq hdiv
  have hlarge : Z < (q : ℝ) := lt_of_not_ge (fun h => hrough q hq h hdiv)
  have hmem : q ∈ (largePrimesReal N Z).filter (fun q => q ^ 2 ∣ N - p) := by
    simp only [largePrimesReal, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨hlt, hq, hndiv, hlarge⟩, hsquare⟩
  have hs : (1 : ℝ) ≤ (((largePrimesReal N Z).filter (fun q => q ^ 2 ∣ N - p)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨q, hmem⟩
  have hm : (0 : ℝ) ≤ (((mediumPrimesReal N Z Y).filter (fun q => q ∣ N - p)).card : ℝ) :=
    Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (if oneMediumTriple Z Y (N - p) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  have hu : (0 : ℝ) ≤ (if zeroMediumTriple Y (N - p) then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num
  unfold shiftScore at hpos
  linarith only [hpos, hs, hm, ht, hu]


theorem kfinite_weight_le (mode : WeightMode) {N p : ℕ} (hp : p.Prime) (hpN : p < N) :
    primeShiftWeight mode N p ≤ Real.log (N : ℝ) / (N : ℝ) * ((N - p : ℕ) : ℝ) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le p) hpN)
  have hp₁ : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < (p : ℝ))
    (by exact_mod_cast hpN.le : (p : ℝ) ≤ (N : ℝ))
  have hratio := (div_le_one hN).mpr (by exact_mod_cast hpN.le : (p : ℝ) ≤ (N : ℝ))
  have hw : modeWeight mode ((p : ℝ) / (N : ℝ)) ≤ 1 - (p : ℝ) / (N : ℝ) := by
    cases mode with
    | linear => exact le_rfl
    | quad =>
      simp only [modeWeight]
      exact mul_le_of_le_one_left (sub_nonneg.mpr hratio) hratio
  unfold primeShiftWeight
  refine (mul_le_mul hlog hw (modeWeight_nonneg mode
    (div_nonneg (Nat.cast_nonneg p) hN.le) hratio) ((Real.log_nonneg hp₁).trans hlog)).trans ?_
  rw [Nat.cast_sub hpN.le]
  apply le_of_eq
  field_simp <;> ring

theorem kfinite_score_le_mass (mode : WeightMode) (N : ℕ) (Z Y : ℝ)
    (hN : 1 ≤ N) (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hNY : (N : ℝ) < Z * Y ^ 3) :
    ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y -
      (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0) ≤
    Real.log (N : ℝ) / (N : ℝ) *
      (∑ m ∈ Finset.Icc 2 N, if (N - m).Prime ∧ good m then (m : ℝ) else 0) := by
  have hnn : 0 ≤ Real.log (N : ℝ) / (N : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hN)) (Nat.cast_nonneg N)
  let S := (sievedPrimesReal N Z).filter (fun p => 2 ≤ N - p ∧ 0 < shiftScore N p Z Y)
  have hs : ∀ p ∈ S, p.Prime ∧ 2 ≤ N - p ∧ good (N - p) := by
    intro p hp
    obtain ⟨hmem, h₂, hpos⟩ := Finset.mem_filter.mp hp
    have hΩ : omegaMult (N - p) ≤ 2 := by
      by_contra h
      have hle := chen_pointwise_score_le hZ1 hZY hNY hmem
      rw [if_neg h] at hle
      exact (not_lt_of_ge hle) hpos
    exact ⟨(Finset.mem_filter.mp hmem).2.1, h₂,
      good_of_shift h₂ hΩ (no_square_of_shiftScore_pos hmem hpos)⟩
  have hpoint : ∀ p ∈ sievedPrimesReal N Z,
      shiftScore N p Z Y * primeShiftWeight mode N p ≤
        (if p = N - 1 then primeShiftWeight mode N p else 0) +
        (if 2 ≤ N - p ∧ 0 < shiftScore N p Z Y then
          Real.log (N : ℝ) / (N : ℝ) * ((N - p : ℕ) : ℝ) else 0) := by
    intro p hp
    have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hw := primeShiftWeight_nonneg mode hprime.one_le hpN.le
    have hle : shiftScore N p Z Y ≤ 1 := by
      unfold shiftScore
      exact (chen_pointwise_score_le hZ1 hZY hNY hp).trans (by split_ifs <;> norm_num)
    have hterm := (mul_le_mul_of_nonneg_right hle hw).trans (one_mul _).le
    by_cases heq : p = N - 1
    · rw [if_pos heq, if_neg (by omega : ¬ (2 ≤ N - p ∧ 0 < shiftScore N p Z Y)), add_zero]
      exact hterm
    rw [if_neg heq, zero_add]
    by_cases hpos : 0 < shiftScore N p Z Y
    · rw [if_pos (And.intro (by omega : 2 ≤ N - p) hpos)]
      exact hterm.trans (kfinite_weight_le mode hprime hpN)
    rw [if_neg (fun h : 2 ≤ N - p ∧ 0 < shiftScore N p Z Y => hpos h.2)]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hpos) hw
  have hsum := Finset.sum_le_sum hpoint
  rw [weighted_shiftScore_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.mul_sum] at hsum
  have hlast : (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => p = N - 1),
      primeShiftWeight mode N p) ≤
      (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0) := by
    by_cases hcond : (N - 1).Prime ∧ 1 ≤ N
    · rw [if_pos hcond]
      have hsub : (sievedPrimesReal N Z).filter (fun p => p = N - 1) ⊆ {N - 1} := by
        intro p hp
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hp).2
      calc
        _ ≤ ∑ p ∈ ({N - 1} : Finset ℕ), primeShiftWeight mode N p := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
            intro p hp _
            rw [Finset.mem_singleton.mp hp]
            exact primeShiftWeight_nonneg mode hcond.1.one_le (Nat.sub_le N 1)
        _ = primeShiftWeight mode N (N - 1) := by simp
    · have hempty : (sievedPrimesReal N Z).filter (fun p => p = N - 1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hp
        have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        have hprime : p.Prime := (Finset.mem_filter.mp hmem).2.1
        exact hcond ⟨heq ▸ hprime, by omega⟩
      rw [if_neg hcond, hempty, Finset.sum_empty]

  have hmain := mul_le_mul_of_nonneg_left (shift_mass_le S hs) hnn
  exact sub_le_iff_le_add.mpr (hsum.trans ((add_le_add hlast hmain).trans (add_comm _ _).le))


private theorem exists_positive_shift (mode : WeightMode) (N : ℕ) (Z Y : ℝ)
    (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hNY : (N : ℝ) < Z * Y ^ 3)
    (hgap : 0 < ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y -
      (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0)) :
    ∃ p ∈ sievedPrimesReal N Z, 2 ≤ N - p ∧ 0 < shiftScore N p Z Y := by
  by_contra hnone
  have hpoint : ∀ p ∈ sievedPrimesReal N Z,
      shiftScore N p Z Y * primeShiftWeight mode N p ≤
        (if p = N - 1 then primeShiftWeight mode N p else 0) := by
    intro p hp
    have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hw := primeShiftWeight_nonneg mode hprime.one_le hpN.le
    by_cases heq : p = N - 1
    · rw [if_pos heq]
      have hle : shiftScore N p Z Y ≤ 1 := by
        unfold shiftScore
        exact (chen_pointwise_score_le hZ1 hZY hNY hp).trans (by split_ifs <;> norm_num)
      exact (mul_le_mul_of_nonneg_right hle hw).trans (by simp)
    · rw [if_neg heq]
      have hle : shiftScore N p Z Y ≤ 0 := le_of_not_gt
        (fun hpos => hnone ⟨p, hp, by omega, hpos⟩)
      exact mul_nonpos_of_nonpos_of_nonneg hle hw
  have hsum := Finset.sum_le_sum hpoint
  rw [weighted_shiftScore_sum, ← Finset.sum_filter] at hsum
  have hlast : (∑ p ∈ (sievedPrimesReal N Z).filter (fun p => p = N - 1),
      primeShiftWeight mode N p) ≤
      (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0) := by
    by_cases hcond : (N - 1).Prime ∧ 1 ≤ N
    · rw [if_pos hcond]
      have hsub : (sievedPrimesReal N Z).filter (fun p => p = N - 1) ⊆ {N - 1} := by
        intro p hp
        exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hp).2
      calc
        _ ≤ ∑ p ∈ ({N - 1} : Finset ℕ), primeShiftWeight mode N p := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
            intro p hp _
            rw [Finset.mem_singleton.mp hp]
            exact primeShiftWeight_nonneg mode hcond.1.one_le (Nat.sub_le N 1)
        _ = primeShiftWeight mode N (N - 1) := by simp
    · have hempty : (sievedPrimesReal N Z).filter (fun p => p = N - 1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hmem, heq⟩ := Finset.mem_filter.mp hp
        have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
        have hprime : p.Prime := (Finset.mem_filter.mp hmem).2.1
        exact hcond ⟨heq ▸ hprime, by omega⟩
      rw [if_neg hcond, hempty, Finset.sum_empty]
  exact (not_lt_of_ge (hsum.trans hlast)) (sub_pos.mp hgap)


theorem kfinite_Z_le (mode : WeightMode) (N : ℕ) (Z Y : ℝ)
    (hZ1 : 1 ≤ Z) (hZY : Z ≤ Y) (hNY : (N : ℝ) < Z * Y ^ 3)
    (hgap : 0 < ordinaryScore mode N Z Y - switchedTripleSum mode N Z Y -
      (if (N - 1).Prime ∧ 1 ≤ N then primeShiftWeight mode N (N - 1) else 0)) :
    Z ≤ (N : ℝ) := by
  obtain ⟨p, hp, h₂, _⟩ := exists_positive_shift mode N Z Y hZ1 hZY hNY hgap
  simp only [sievedPrimesReal, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (show N - p ≠ 1 by omega)
  have hle : q ≤ N := (Nat.le_of_dvd (by omega : 0 < N - p) hd).trans (Nat.sub_le _ _)
  have hgt : Z < (q : ℝ) := lt_of_not_ge (fun h => hp.2.2.2 q hq h hd)
  exact hgt.le.trans (by exact_mod_cast hle)

end
end Ideal
