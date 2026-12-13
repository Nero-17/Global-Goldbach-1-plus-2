import WRepresentation
import TTransfer
import MPrefixFinal

namespace Ideal
open scoped Classical

theorem uniform_sieve (N : ℕ) (hN : 4 ≤ N) (he : Even N)
    (lo : N < 2628072000000 →
       ∃ m ∈ Finset.Icc 2 N, (N-m).Prime ∧ good m ∧ N ≤ 2*m)
    (hi : 2628072000000 ≤ N →
      (N : ℝ)^2 / (25 * 10^10 * Real.log N ^ 2) ≤
        (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0) ∧
      8^5 * (N : ℝ)^6 ≤ 5^5 *
        (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0)^5) :
    (N : ℝ) / (4*10^11 * Real.log N ^ 2) ≤
      (((Finset.Icc 2 N).filter fun m => (N-m).Prime ∧ good m ∧ big N m).card : ℝ) ∧
    (N : ℝ)^2 / (2*10^11 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime then (m : ℝ) * (weight N m : ℝ) else 0) := by
  rcases lt_or_ge N 2628072000000 with h | h
  · exact prefix_transfer hN he h (lo h)
  obtain ⟨ha, hm⟩ := hi h
  exact transfer N (by omega) ha hm
    (fun _ _ => big_of_good) (fun _ _ => weight_good)
    (fun _ _ => weight_good_large) (fun m _ => weight_lower N m)
    (fun _ _ => weight_large)

theorem strict_from_sieve {N : ℕ} (hN : 4 ≤ N)
    (hw : (N : ℝ)^2 / (2*10^11 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime then (m : ℝ) * (weight N m : ℝ) else 0)) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q < r ∧ N = p + q * r) := by
  have h : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hl := Real.log_pos h
  exact representation_of_weight_sum (lt_of_lt_of_le (by positivity) hw)

#print axioms uniform_sieve
#print axioms strict_from_sieve
end Ideal

