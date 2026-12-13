import PrimeCount
import JFinal

namespace Ideal51
open Ideal
open scoped Classical

theorem first_primes (N : ℕ) (hN : 4 ≤ N) (he : Even N) :
    (N : ℝ) / (4*10^11 * Real.log N ^ 2) ≤
      (((Finset.Icc 2 N).filter fun p => p.Prime ∧
        ((N-p).Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ N-p = q*r) ∧
        (∃ q : ℕ, q.Prime ∧ q ∣ N-p ∧ N^3 < q^10)).card : ℝ) :=
  count_first_primes N (quantitative_all_reduced N hN he).1

#print axioms first_primes
#print axioms goldbach_distinct_reduced
end Ideal51

