import WDefs

namespace Ideal
open scoped Classical

private theorem mid_square {m : ℕ} (hm : 0 < m)
    (hlen : m.primeFactorsList.length ≤ 2) (hbad : ¬good m) :
    ∃ q : ℕ, 1 ≤ q ∧ m = q * q := by
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm.ne'
  match hL : m.primeFactorsList with
  | [] =>
    rw [hL] at hprod
    exact ⟨1, le_rfl, by simpa using hprod.symm⟩
  | [q] =>
    have hq : q.Prime :=
      Nat.prime_of_mem_primeFactorsList (show q ∈ m.primeFactorsList by rw [hL]; simp)
    have hqm : m = q := by rw [hL] at hprod; simpa using hprod.symm
    exact (hbad (.inl (hqm.symm ▸ hq))).elim
  | [q, r] =>
    have hq : q.Prime :=
      Nat.prime_of_mem_primeFactorsList (show q ∈ m.primeFactorsList by rw [hL]; simp)
    have hr : r.Prime :=
      Nat.prime_of_mem_primeFactorsList (show r ∈ m.primeFactorsList by rw [hL]; simp)
    have hqr : m = q * r := by rw [hL] at hprod; simpa using hprod.symm
    rcases lt_trichotomy q r with hlt | heq | hgt
    · exact (hbad (.inr ⟨q,r,hq,hr,hlt,hqr⟩)).elim
    · exact ⟨q, hq.one_le, by rw [hqr, heq]⟩
    · exact (hbad (.inr ⟨r,q,hr,hq,hgt,hqr.trans (Nat.mul_comm q r)⟩)).elim
  | _ :: _ :: _ :: _ => simp [hL] at hlen

theorem mid_mass {N : ℕ} (hN : 2628072000000 ≤ N)
    (s : Finset ℕ) (w : ℕ → ℝ)
    (hc : ∀ p ∈ s, p < N ∧ p.Prime ∧ (N-p).primeFactorsList.length ≤ 2)
    (hu : ∀ p ∈ s, w p ≤ 43/4)
    (hl : ∀ p ∈ s, w p * N ≤ 43 * ((N-p : ℕ) : ℝ))
    (hg : (N : ℝ)/40000 ≤ ∑ p ∈ s, w p) :
    (N : ℝ)^2 / 2580000 ≤
      ∑ m ∈ Finset.Icc 2 N, if (N-m).Prime ∧ good m then (m : ℝ) else 0 := by
  let t := s.filter fun p => good (N-p)
  let b := s.filter fun p => ¬good (N-p)
  have hb : b ⊆ (Finset.Icc 1 (Nat.sqrt N)).image (fun i : ℕ => N-i*i) := by
    intro p hp
    obtain ⟨hps,hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlt,_,hlen⟩ := hc p hps
    obtain ⟨q,hq,heq⟩ := mid_square (Nat.sub_pos_of_lt hlt) hlen hbad
    have hqN : q*q ≤ N := heq.ge.trans (Nat.sub_le N p)
    exact Finset.mem_image.mpr ⟨q,Finset.mem_Icc.mpr ⟨hq,Nat.le_sqrt.mpr hqN⟩,
      by change N-q*q = p; rw [← heq]; exact Nat.sub_sub_self hlt.le⟩
  have hbcard : b.card ≤ Nat.sqrt N := by
    simpa using (Finset.card_le_card hb).trans Finset.card_image_le
  have hroot : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le N
  have hcount : (b.card : ℝ) ≤ Real.sqrt (N : ℝ) :=
    le_trans (by exact_mod_cast hbcard : (b.card : ℝ) ≤ Nat.sqrt N) hroot
  have hbad : ∑ p ∈ b, w p ≤ Real.sqrt (N : ℝ) * (43/4) := by
    calc
      _ ≤ ∑ _p ∈ b, (43/4 : ℝ) :=
        Finset.sum_le_sum fun p hp => hu p (Finset.mem_filter.mp hp).1
      _ = (b.card : ℝ) * (43/4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by norm_num)
  have hsplit : (∑ p ∈ t, w p) + (∑ p ∈ b, w p) = ∑ p ∈ s, w p :=
    by
      simp only [t, b, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : good (N-p) <;> simp [h]
  have hn : (2628072000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : (1620000 : ℝ) ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith only [hn]
  have ht : (N : ℝ)/60000 ≤ ∑ p ∈ t, w p := by
    nlinarith only [hg, hbad, hsplit, Real.sq_sqrt (Nat.cast_nonneg N),
      mul_nonneg (sub_nonneg.mpr hr) (Real.sqrt_nonneg (N : ℝ))]
  let f : ℕ → ℝ := fun m => if (N-m).Prime ∧ good m then (m : ℝ) else 0
  have hsub : t.image (fun p => N-p) ⊆ Finset.Icc 2 N := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    refine Finset.mem_Icc.mpr ⟨?_, Nat.sub_le _ _⟩
    rcases (Finset.mem_filter.mp hp).2 with h | ⟨q,r,hq,hr,_,eq⟩
    · exact h.two_le
    · rw [eq]
      exact hq.two_le.trans (Nat.le_mul_of_pos_right _ hr.pos)
  have hinj : Set.InjOn (fun p : ℕ => N-p) ↑t := by
    intro p hp q hq heq
    have h1 := (hc p (Finset.mem_filter.mp hp).1).1
    have h2 := (hc q (Finset.mem_filter.mp hq).1).1
    change N-p = N-q at heq
    omega
  have hm : (∑ p ∈ t, w p) * N ≤ 43 * ∑ m ∈ Finset.Icc 2 N, f m := by
    calc
      _ = ∑ p ∈ t, w p * N := Finset.sum_mul _ _ _
      _ ≤ ∑ p ∈ t, 43 * f (N-p) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hps,hgood⟩ := Finset.mem_filter.mp hp
        obtain ⟨hlt,hprime,_⟩ := hc p hps
        have hh : (N-(N-p)).Prime ∧ good (N-p) :=
          ⟨by rwa [Nat.sub_sub_self hlt.le], hgood⟩
        simp only [f, if_pos hh]
        exact hl p hps
      _ = 43 * ∑ m ∈ t.image (fun p => N-p), f m := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro m _ _
        unfold f
        split <;> positivity
  change (N : ℝ)^2 / 2580000 ≤ ∑ m ∈ Finset.Icc 2 N, f m
  nlinarith only [hm, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) N)]

end Ideal

