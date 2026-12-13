import SqResidue

namespace Q248Pilot

private theorem square_root_close {u v : ℕ}
    (h : u ^ 2 ≤ v ^ 2 + 30030 * 5800000) : u < v + 420420 := by
  by_contra! apart
  have bound : (v + 420420) ^ 2 ≤ u ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul apart apart
  nlinarith [Nat.zero_le v]

private theorem square_root_unique {u v : ℕ}
    (rem : u % 30030 = v % 30030)
    (quot : (u / 30030) % 14 = (v / 30030) % 14)
    (uv : u < v + 420420) (vu : v < u + 420420) : u = v := by
  have decomposed (z : ℕ) :
      z % 30030 + 30030 * ((z / 30030) % 14) + 420420 * (z / 30030 / 14) = z := by
    have h := Nat.mod_add_div z 30030
    have k := Nat.mod_add_div (z / 30030) 14
    omega
  have first := decomposed u
  have second := decomposed v
  rw [rem, quot] at first
  rcases lt_trichotomy (u / 30030 / 14) (v / 30030 / 14) with less | same | more <;> omega

private theorem pairs_bound (s a : Finset ℕ) (f g : ℕ → ℕ)
    (hf : ∀ k ∈ s, f k ∈ a) (hg : ∀ k ∈ s, g k < 14)
    (hinj : ∀ k ∈ s, ∀ l ∈ s, f k = f l → g k = g l → k = l) :
    s.card ≤ a.card * 14 := by
  calc
    s.card ≤ (a ×ˢ Finset.range 14).card := by
      refine Finset.card_le_card_of_injOn (fun k => (f k, g k)) ?_ ?_
      · intro k hk
        exact Finset.mem_product.mpr ⟨hf k hk, Finset.mem_range.mpr (hg k hk)⟩
      · intro k hk l hl he
        exact hinj k hk l hl (congrArg Prod.fst he) (congrArg Prod.snd he)
    _ = _ := by rw [Finset.card_product, Finset.card_range]

private theorem root_in_range {x r : ℕ} (h : x^2 % 30030 = r) :
    x % 30030 ∈ ((Finset.range 30030).filter (fun i : ℕ => i ^ 2 % 30030 = r)) := by
  have he : (x % 30030)^2 % 30030 = r := (Nat.pow_mod x 2 30030).symm.trans h
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt x (by decide : 0 < 30030)), he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem square_count {n b : ℕ} (s : Finset ℕ) (hN : n ≤ 2677530181760)
    (hbelow : ∀ k ∈ s, b + 30030 * k ≤ n)
    (hwidth : ∀ k ∈ s, k < 5800000)
    (hsq : ∀ k ∈ s, ∃ q : ℕ, n - (b + 30030 * k) = q ^ 2) :
    s.card ≤ 448 := by
  choose! root hroot using hsq
  have identity (k : ℕ) (hk : k ∈ s) : n - b = root k ^ 2 + 30030 * k := by
    have below := hbelow k hk
    have sq := hroot k hk
    omega
  have close (k l : ℕ) (hk : k ∈ s) (hl : l ∈ s) : root k < root l + 420420 := by
    apply square_root_close
    have first := identity k hk
    have second := identity l hl
    have width := hwidth l hl
    omega
  have hf (k : ℕ) (hk : k ∈ s) :
      root k % 30030 ∈ ((Finset.range 30030).filter
        (fun i : ℕ => i ^ 2 % 30030 = (n-b) % 30030)) := by
    have he : root k ^ 2 % 30030 = (n-b) % 30030 := by
      rw [identity k hk, Nat.add_mul_mod_self_left]
    exact root_in_range he
  have hinj (k : ℕ) (hk : k ∈ s) (l : ℕ) (hl : l ∈ s)
      (rem : root k % 30030 = root l % 30030)
      (quot : (root k / 30030) % 14 = (root l / 30030) % 14) : k = l := by
    have eq := square_root_unique rem quot (close k l hk hl) (close l k hl hk)
    have first := identity k hk
    have second := identity l hl
    rw [eq] at first
    omega
  exact (pairs_bound s ((Finset.range 30030).filter
        (fun i : ℕ => i ^ 2 % 30030 = (n-b) % 30030))
        (fun k => root k % 30030) (fun k => (root k / 30030) % 14)
        hf (fun k _ => Nat.mod_lt _ (by decide : 0 < 14)) hinj).trans
      (Nat.mul_le_mul_right 14 (square_residue_bound ((n - b) % 30030)))

end Q248Pilot
