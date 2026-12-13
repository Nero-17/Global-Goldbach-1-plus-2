import TCount
import TWeight
import TNumeric
import TTriangle

namespace Ideal
open scoped Classical

theorem transfer (N : ℕ) (hn : 0 < N)
    (ha : (N : ℝ)^2 / (25 * 10^10 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0))
    (hm : 8^5 * (N : ℝ)^6 ≤ 5^5 *
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0)^5)
    (hbig : ∀ m ∈ Finset.Icc 2 N, good m → N ^ 3 < m ^ 5 → big N m)
    (hgood : ∀ m ∈ Finset.Icc 2 N, good m → 0 ≤ weight N m)
    (hstrong : ∀ m ∈ Finset.Icc 2 N, good m → N ^ 3 < m ^ 5 → 2 ≤ weight N m)
    (hsmall : ∀ m ∈ Finset.Icc 2 N, -1 ≤ weight N m)
    (hlarge : ∀ m ∈ Finset.Icc 2 N, N ^ 3 < m ^ 5 → 0 ≤ weight N m) :
    (N : ℝ) / (4*10^11 * Real.log N ^ 2) ≤
      (((Finset.Icc 2 N).filter fun m => (N-m).Prime ∧ good m ∧ big N m).card : ℝ) ∧
    (N : ℝ)^2 / (2*10^11 * Real.log N ^ 2) ≤
      (∑ m ∈ Finset.Icc 2 N, if (N-m).Prime then (m : ℝ) * (weight N m : ℝ) else 0) := by
  have hn' : (0 : ℝ) < N := by exact_mod_cast hn
  have hs : (0 : ℝ) ≤ (∑ m ∈ Finset.Icc 2 N, if m ^ 5 ≤ N ^ 3 then (m : ℝ) else 0) := by
    refine Finset.sum_nonneg ?_
    intro m _
    split <;> positivity
  have hz : (0 : ℝ) ≤ (N : ℝ)^2 / (25 * 10^10 * Real.log N ^ 2) := by positivity
  have bounds := transfer_numeric _ _ _ _ _ hn' (hz.trans ha)
    hs (triangle N) hm (count_bound N hbig) (weight_bound N hgood hstrong hsmall hlarge)
  exact transfer_log _ _ _ _ hn' ha bounds.1 bounds.2

end Ideal

