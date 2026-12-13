import Uniform
import MHigh8
import P51Prefix
import MMidNumeric
import MMidBridge
import BGapInterval
import GRHCompact.New.Main

namespace Ideal51
open Ideal
open scoped Classical

theorem quantitative_of_interval (cells : OnePlusTwoGRH.BGap.Interval 2628072000000 4002000000000000000)
    (N : ℕ) (hN : 4 ≤ N) (he : Even N) :
    (N : ℝ) / (4*10^11 * Real.log N ^ 2) ≤
      (((Finset.Icc 2 N).filter fun m => (N-m).Prime ∧ good m ∧ big N m).card : ℝ) ∧
    (N : ℝ)^2 / (2*10^11 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime then (m : ℝ) * (weight N m : ℝ) else 0) := by
  by_cases low : N < 2628072000000
  · exact Ideal.prefix51_transfer hN he low
  apply uniform_sieve N hN he (fun hh => False.elim (low hh))
  intro hl
  by_cases hh : 4 * 10^18 ≤ N
  · exact high_inputs8 N he hh New.grh
  · have hu : N < 4002000000000000000 := by omega
    obtain ⟨z,hz,hg⟩ := cells New.grh N hl hu he
    exact mid_transfer_inputs hl (mid_mass_of_G hl hu hz hg)

theorem strict_of_interval (cells : OnePlusTwoGRH.BGap.Interval 2628072000000 4002000000000000000)
    (N : ℕ) (hN : 4 ≤ N) (he : Even N) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + q) ∨
    (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q < r ∧ N = p + q * r) :=
  strict_from_sieve hN (quantitative_of_interval cells N hN he).2

#print axioms quantitative_of_interval
#print axioms strict_of_interval
end Ideal51


