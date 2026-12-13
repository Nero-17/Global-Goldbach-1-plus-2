import Mathlib

namespace Q248Pilot

/-- A complement with two prime factors has distinct factors when it is not a square. -/
theorem strict_to_representation {n : ℕ}
    (h : ∃ p : ℕ, p.Prime ∧ 2 ≤ n - p ∧ (n - p).primeFactorsList.length ≤ 2 ∧
      ∀ q : ℕ, n - p ≠ q^2) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n) ∨
      (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q < r ∧ p + q * r = n) := by
  obtain ⟨p, hp, lower, count, nonsquare⟩ := h
  have total : p + (n - p) = n := by omega
  have product := Nat.prod_primeFactorsList (n := n - p) (by omega)
  have primes : ∀ q ∈ (n - p).primeFactorsList, Nat.Prime q :=
    fun _ member => Nat.prime_of_mem_primeFactorsList member
  generalize factors : (n - p).primeFactorsList = l at product primes count
  cases l with
  | nil =>
    simp at product
    omega
  | cons q rest =>
    have hq := primes q (by simp)
    cases rest with
    | nil =>
      simp only [List.prod_cons, List.prod_nil, mul_one] at product
      exact Or.inl ⟨p, q, hp, hq, by rw [product, total]⟩
    | cons r tail =>
      have hr := primes r (by simp)
      cases tail with
      | nil =>
        simp only [List.prod_cons, List.prod_nil, mul_one] at product
        rcases lt_trichotomy q r with hqr | same | hrq
        · exact Or.inr ⟨p, q, r, hp, hq, hr, hqr, by rw [product, total]⟩
        · subst r
          exact False.elim (nonsquare q (by simpa only [pow_two] using product.symm))
        · exact Or.inr ⟨p, r, q, hp, hr, hq, hrq, by rw [Nat.mul_comm r q, product, total]⟩
      | cons _ _ => simp at count

end Q248Pilot
