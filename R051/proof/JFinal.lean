import JAssembly
import JActual

namespace Ideal51
open Ideal
open scoped Classical
theorem quantitative_all_reduced
    (N : ℕ) (hN : 4 ≤ N) (he : Even N) :
    (N : ℝ) / (4*10^11 * Real.log N ^ 2) ≤
      (((Finset.Icc 2 N).filter fun m => (N-m).Prime ∧ good m ∧ big N m).card : ℝ) ∧
    (N : ℝ)^2 / (2*10^11 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime then (m : ℝ) * (weight N m : ℝ) else 0) := by
  exact quantitative_of_interval Ideal51.actual N hN he

theorem goldbach_distinct_reduced (N : ℕ) (hN : 4 ≤ N) (he : Even N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q < r ∧ N = p + q * r) :=
  strict_from_sieve hN (quantitative_all_reduced N hN he).2

#print axioms quantitative_all_reduced
#print axioms goldbach_distinct_reduced
end Ideal51

