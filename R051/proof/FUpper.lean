import FStep

namespace Ideal
open Finset

private def oddInitial (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun m => ¬ 2 ∣ m)

private lemma odd_log_step {a b : ℝ} (ha : 0 < a) (hab : a + 2 = b)
    {u : ℝ} (hu : Real.log b ≤ u) :
    max (u - Real.log b) 0 / b + (u - Real.log b)^2 / 4 ≤
      (u - Real.log a)^2 / 4 := by
  have hb : 0 < b := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have hd : 2 / b ≤ Real.log b - Real.log a := by
    have he : a / b + 2 / b = 1 := by rw [← add_div, hab, div_self hb.ne']
    linarith
  have ht := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hu)
  rw [max_eq_left (sub_nonneg.mpr hu)]
  rw [← mul_div_assoc] at ht
  have hx : (u - Real.log b) * 2 / b = 2 * ((u - Real.log b) / b) := by ring
  rw [hx] at ht
  nlinarith only [ht, sq_nonneg (Real.log b - Real.log a)]

private lemma odd_partial (u : ℝ) (n : ℕ) (hn : 1 ≤ n) (hu : Real.log n ≤ u) :
    (∑ m ∈ oddInitial n, max (u - Real.log m) 0 / (m : ℝ)) +
      (u - Real.log n)^2 / 4 ≤ u + u^2 / 4 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      have he : oddInitial 1 = {1} := by
        ext m
        simp only [oddInitial, mem_filter, mem_Icc, mem_singleton]
        omega
      simp only [Nat.cast_one, Real.log_one] at hu
      simp [he, max_eq_left hu]
    by_cases h2 : 2 ∣ n
    · have he : oddInitial n = oddInitial (n - 1) := by
        ext m
        simp only [oddInitial, mem_filter, mem_Icc]
        omega
      have hp : 0 < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hl := Real.log_le_log hp (show ((n - 1 : ℕ) : ℝ) ≤ n by
        exact_mod_cast (show n - 1 ≤ n by omega))
      have hprev := ih (n - 1) (by omega) (by omega) (hl.trans hu)
      rw [he]
      have hs := pow_le_pow_left₀ (sub_nonneg.mpr hu) (sub_le_sub_left hl u) 2
      linarith only [hprev, hs]
    · have he : oddInitial n = insert n (oddInitial (n - 2)) := by
        ext m
        simp only [oddInitial, mem_filter, mem_Icc, mem_insert]
        omega
      have hnot : n ∉ oddInitial (n - 2) := by
        simp only [oddInitial, mem_filter, mem_Icc]
        omega
      have hp : 0 < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
      have heq : ((n - 2 : ℕ) : ℝ) + 2 = n := by
        exact_mod_cast (show n - 2 + 2 = n by omega)
      have hl := Real.log_le_log hp (show ((n - 2 : ℕ) : ℝ) ≤ n by linarith)
      have hprev := ih (n - 2) (by omega) (by omega) (hl.trans hu)
      rw [he, sum_insert hnot]
      linarith only [hprev, odd_log_step hp heq hu]

theorem F_upper (N : ℕ) (hN : 1 ≤ N) :
    F N {2} (4 * Real.log N) ≤ 4 * Real.log N + 4 * (Real.log N)^2 := by
  have hpow : 1 ≤ N^4 := one_le_pow₀ hN
  have hlog : Real.log ((N^4 : ℕ) : ℝ) ≤ 4 * Real.log N := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h := odd_partial (4 * Real.log N) (N^4) hpow hlog
  have he : (Icc 1 (N^4)).filter (fun m => ∀ q ∈ ({2} : Finset ℕ), ¬ q ∣ m) =
      oddInitial (N^4) := by
    ext m
    simp [oddInitial]
  unfold F
  rw [he]
  nlinarith only [h, sq_nonneg (4 * Real.log N - Real.log ((N^4 : ℕ) : ℝ))]

end Ideal

