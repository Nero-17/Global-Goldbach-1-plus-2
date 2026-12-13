import Mathlib

namespace Q248Pilot

private theorem combine_residues {i j m n : ℕ} (coprime : Nat.Coprime m n)
    (first : i % m = j % m) (second : i % n = j % n) :
    i % (m * n) = j % (m * n) := by
  have ordered {x y : ℕ} (le : x ≤ y) (left : x % m = y % m)
      (right : x % n = y % n) : x % (m * n) = y % (m * n) := by
    have left_dvd : x % m = y % m ↔ m ∣ y - x := Nat.modEq_iff_dvd' le
    have right_dvd : x % n = y % n ↔ n ∣ y - x := Nat.modEq_iff_dvd' le
    have both : x % (m * n) = y % (m * n) ↔ m * n ∣ y - x := Nat.modEq_iff_dvd' le
    exact both.mpr (coprime.mul_dvd_of_dvd_of_dvd (left_dvd.mp left) (right_dvd.mp right))
  rcases le_total i j with le | ge
  · exact ordered le first second
  · exact (ordered ge first.symm second.symm).symm

/-- For each small modulus the finite check compares only its own residues. -/
private theorem same_half_residue (p : ℕ) (positive : 0 < p) (factor : p ∣ 30030)
    (checked : ∀ x y : Fin p, x.val ^ 2 % p = y.val ^ 2 % p →
      decide (x.val ≤ p / 2) = decide (y.val ≤ p / 2) → x.val = y.val)
    {i j : ℕ} (squares : i ^ 2 % 30030 = j ^ 2 % 30030)
    (side : decide (i % p ≤ p / 2) = decide (j % p ≤ p / 2)) :
    i % p = j % p := by
  have same : i ^ 2 % 30030 % p = j ^ 2 % 30030 % p :=
    congrArg (fun k : ℕ => k % p) squares
  rw [Nat.mod_mod_of_dvd _ factor, Nat.mod_mod_of_dvd _ factor,
    Nat.pow_mod i 2 p, Nat.pow_mod j 2 p] at same
  exact checked ⟨i % p, Nat.mod_lt i positive⟩ ⟨j % p, Nat.mod_lt j positive⟩ same side

private def square_sides (i : ℕ) : Bool × Bool × Bool × Bool × Bool :=
  (decide (i % 3 ≤ 3 / 2), decide (i % 5 ≤ 5 / 2), decide (i % 7 ≤ 7 / 2),
    decide (i % 11 ≤ 11 / 2), decide (i % 13 ≤ 13 / 2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem square_sides_injective {i j : ℕ} (hi : i < 30030) (hj : j < 30030)
    (squares : i ^ 2 % 30030 = j ^ 2 % 30030) (sides : square_sides i = square_sides j) :
    i = j := by
  unfold square_sides at sides
  obtain ⟨side3, rest5⟩ := Prod.mk.inj sides
  obtain ⟨side5, rest7⟩ := Prod.mk.inj rest5
  obtain ⟨side7, rest11⟩ := Prod.mk.inj rest7
  obtain ⟨side11, side13⟩ := Prod.mk.inj rest11
  have mod2 := same_half_residue 2 (by decide) (by decide) (by decide +kernel) squares
    (by rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; omega)
  have mod3 := same_half_residue 3 (by decide) (by decide) (by decide +kernel) squares side3
  have mod5 := same_half_residue 5 (by decide) (by decide) (by decide +kernel) squares side5
  have mod7 := same_half_residue 7 (by decide) (by decide) (by decide +kernel) squares side7
  have mod11 := same_half_residue 11 (by decide) (by decide) (by decide +kernel) squares side11
  have mod13 := same_half_residue 13 (by decide) (by decide) (by decide +kernel) squares side13
  have mod6 := combine_residues (by decide : Nat.Coprime 2 3) mod2 mod3
  have mod30 := combine_residues (by decide : Nat.Coprime 6 5) mod6 mod5
  have mod210 := combine_residues (by decide : Nat.Coprime 30 7) mod30 mod7
  have mod2310 := combine_residues (by decide : Nat.Coprime 210 11) mod210 mod11
  have full : i % 30030 = j % 30030 :=
    combine_residues (by decide : Nat.Coprime 2310 13) mod2310 mod13
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at full

/-- Parity is fixed by the square. Each of the five odd factors needs one bit. -/
theorem square_residue_bound (r : ℕ) :
    ((Finset.range 30030).filter (fun i : ℕ => i ^ 2 % 30030 = r)).card ≤ 32 := by
  have size : (Finset.univ : Finset (Bool × Bool × Bool × Bool × Bool)).card = 32 := by
    simp [Fintype.card_prod]
  rw [← size]
  apply Finset.card_le_card_of_injOn square_sides
  · intro i _
    exact Finset.mem_univ _
  · intro i hi j hj sides
    obtain ⟨inside_i, square_i⟩ := Finset.mem_filter.mp hi
    obtain ⟨inside_j, square_j⟩ := Finset.mem_filter.mp hj
    exact square_sides_injective (Finset.mem_range.mp inside_i) (Finset.mem_range.mp inside_j)
      (square_i.trans square_j.symm) sides

end Q248Pilot
