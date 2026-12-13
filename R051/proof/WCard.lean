import WDefs

namespace Ideal

theorem large_card {N m : ℕ} (hm : 2 ≤ m) (hN : m ≤ N) :
    (largeFactors N m).card ≤ 3 := by
  have hsub : largeFactors N m ⊆ m.primeFactors :=
    Finset.filter_subset _ _
  have hdvd : (∏ q ∈ largeFactors N m, q) ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q) hsub).trans
      m.prod_primeFactors_dvd
  have hle : (∏ q ∈ largeFactors N m, q) ≤ N :=
    (Nat.le_of_dvd (by omega : 0 < m) hdvd).trans hN
  by_contra! h
  have hgt : 1 < N := by omega
  have hbad : N ^ 10 < N ^ 10 := calc
    N ^ 10 < N ^ (3 * (largeFactors N m).card) :=
      pow_lt_pow_right₀ hgt (by omega)
    _ = ∏ _q ∈ largeFactors N m, N ^ 3 := by rw [pow_mul, Finset.prod_const]
    _ ≤ ∏ q ∈ largeFactors N m, q ^ 10 := by
      apply Finset.prod_le_prod
      intro q hq
      exact le_of_lt (Finset.mem_filter.mp hq).2
    _ = (∏ q ∈ largeFactors N m, q) ^ 10 := by rw [Finset.prod_pow]
    _ ≤ N ^ 10 := Nat.pow_le_pow_left hle 10
  exact lt_irrefl _ hbad

end Ideal
