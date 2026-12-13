import OOdd
import OnePlusTwoGRH.GeneralOrdinaryGeometry

namespace Ideal

open OnePlusTwoGRH
open scoped BigOperators Classical

/- The parity argument follows OnePlusTwoGRH.GeneralOrdinaryGeometry
   (Change of Basis Project, 386c0473). -/
private theorem quotient_odd_r51 {N Z p d : ℕ} (hZ : 3 ≤ Z) (hEven : Even N)
    (hp : p ∈ candidates N Z) (hd : d ∣ N - p) :
    ((N - p) / d) % 2 = 1 := by
  obtain ⟨hR, hprime, _, _, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hZp, hpN⟩ := Finset.mem_Ico.mp hR
  have hodd : Odd p := Nat.odd_iff.mpr
    (hprime.eq_two_or_odd.resolve_left (by omega))
  have hm : (N - p) % 2 = 1 := by
    obtain ⟨u, hu⟩ := hEven
    obtain ⟨v, hv⟩ := hodd
    omega
  by_contra hh
  have h0 : ((N - p) / d) % 2 = 0 := by omega
  have hk := congrArg (fun n : ℕ => n % 2) (Nat.mul_div_cancel' hd)
  rw [Nat.mul_mod, h0, hm, mul_zero, Nat.zero_mod] at hk
  omega

theorem chargeWeight_odd_r51 {N Z q : ℕ} (hN : 0 < N) (hZ : 3 ≤ Z)
    (he : Even N) (hq : 0 < q) :
    chargeWeight N Z (q ^ 2) ≤ Real.log (N : ℝ) / 12 * ((N : ℝ) / (q : ℝ)^2 + 2) := by
  let s := (candidates N Z).filter (fun p => q ^ 2 ∣ N - p)
  let f := fun p : ℕ => ((N - p) / (q ^ 2)) / 2
  let t := (N : ℝ) / (q : ℝ)^2
  let k := ((N - 1) / (q ^ 2) + 1) / 2
  let g := fun j : ℕ => (((2*j+1 : ℕ) : ℝ) / t) * (1 - (((2*j+1 : ℕ) : ℝ) / t))
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have ht : 0 < t := div_pos hNR (pow_pos hqR _)
  have hlog : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hk (j : ℕ) (hj : j ∈ Finset.range k) : ((2*j+1 : ℕ) : ℝ) < t := by
    have hj' := Finset.mem_range.mp hj
    unfold k at hj'
    have hle : 2*j+1 ≤ (N-1)/(q^2) := by omega
    have hmul := (Nat.le_div_iff_mul_le (pow_pos hq 2)).mp hle
    have hlt : (2*j+1)*q^2 < N := by omega
    exact (lt_div_iff₀ (pow_pos hqR 2)).mpr (by exact_mod_cast hlt)
  have hnonneg (j : ℕ) (hj : j ∈ Finset.range k) : 0 ≤ g j := by
    unfold g
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr ((div_le_one ht).mpr (hk j hj).le))
  have hindex (p : ℕ) (hp : p ∈ s) :
      2 * f p + 1 = (N - p) / q^2 := by
    obtain ⟨hc, hd⟩ := Finset.mem_filter.mp hp
    have hodd := quotient_odd_r51 hZ he hc hd
    unfold f
    omega
  have hrepr (p : ℕ) (hp : p ∈ s) : q^2 * (2 * f p + 1) = N - p := by
    rw [hindex p hp]
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hp).2
  have hpin (p : ℕ) (hp : p ∈ s) : p ∈ Finset.Ico Z N :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hsub : s.image f ⊆ Finset.range k := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
    have hpZ := (Finset.mem_Ico.mp (hpin p hp)).1
    have hle : (N-p)/(q^2) ≤ (N-1)/(q^2) :=
      Nat.div_le_div_right (show N-p ≤ N-1 by omega)
    have hi := hindex p hp
    apply Finset.mem_range.mpr
    unfold k
    omega
  have hinj : Set.InjOn f s := by
    intro p hp r hr h
    have hpn := (Finset.mem_Ico.mp (hpin p hp)).2
    have hrn := (Finset.mem_Ico.mp (hpin r hr)).2
    have hm := hrepr p hp
    rw [h, hrepr r hr] at hm
    omega
  have hweight (p : ℕ) (hp : p ∈ s) :
      weight N p ≤ Real.log (N : ℝ) * g (f p) := by
    obtain ⟨hpZ, hpN⟩ := Finset.mem_Ico.mp (hpin p hp)
    have hpR : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hpNR : (p : ℝ) ≤ N := by exact_mod_cast hpN.le
    have hratio : ((2 * f p + 1 : ℕ) : ℝ) / t = 1 - (p : ℝ) / N := by
      have hmul : (q : ℝ)^2 * ((2 * f p + 1 : ℕ) : ℝ) = (N : ℝ) - p := by
        rw [← Nat.cast_sub hpN.le]
        exact_mod_cast hrepr p hp
      rw [div_eq_iff ht.ne']
      unfold t
      field_simp
      nlinarith only [hmul]
    have hg := hnonneg (f p) (hsub (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
    have heq : weight N p = Real.log (p : ℝ) * g (f p) := by
      have hunit : 0 < (p : ℝ) / N ∧ (p : ℝ) / N ≤ 1 :=
        ⟨div_pos hpR hNR, (div_le_one hNR).mpr hpNR⟩
      simp only [weight, if_pos hunit, g, hratio]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log hpR hpNR) hg
  calc
    chargeWeight N Z (q ^ 2) ≤ ∑ p ∈ s, Real.log (N : ℝ) * g (f p) :=
      Finset.sum_le_sum hweight
    _ = Real.log (N : ℝ) * ∑ j ∈ s.image f, g j := by
      rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ Real.log (N : ℝ) * ∑ j ∈ Finset.range k, g j :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hnonneg j hj)) hlog
    _ ≤ Real.log (N : ℝ) * ((t + 2) / 12) :=
      mul_le_mul_of_nonneg_left (odd_kernel_r51 t k ht hk) hlog
    _ = _ := by unfold t; ring

end Ideal
