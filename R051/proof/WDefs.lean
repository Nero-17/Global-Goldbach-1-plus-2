import Mathlib

namespace Ideal

def good (m : ℕ) : Prop :=
  m.Prime ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < r ∧ m = q * r

def big (N m : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ N ^ 3 < q ^ 10

def smallFactors (N m : ℕ) := m.primeFactors.filter (fun q => q ^ 10 ≤ N ^ 3)
def largeFactors (N m : ℕ) := m.primeFactors.filter (fun q => N ^ 3 < q ^ 10)
def repeatedFactors (m : ℕ) := m.primeFactors.filter (fun q => q ^ 2 ∣ m)
def charge (N m : ℕ) := (smallFactors N m).card + 2 * (repeatedFactors m).card
def score (N m d t : ℕ) : ℤ :=
  2 * ((2 - d : ℕ) : ℤ) - (if d = 0 ∧ t = 3 then 4 else 0) -
  (if d = 1 ∧ 2 ≤ t then 2 else 0) - (if 2 < d ∧ m ^ 2 ≤ N then 1 else 0)
def weight (N m : ℕ) : ℤ :=
  score N m (charge N m) (largeFactors N m).card

end Ideal
