import OnePlusTwoGRH.GeneralOrdinaryData

namespace OnePlusTwoGRH

/-- Only the third field enters the head or its product. -/
private def volumeCut (z : ℕ) : OrdinaryParams := ⟨0, 0, z, 0⟩

private theorem volumeCut_step (z : ℕ) :
    (volumeCut z).head.prod ≤ (volumeCut (z+1)).head.prod ∧
      ∀ N : ℕ, volume N (z+1) ≤ volume N z := by
  have append : (volumeCut (z+1)).head = (volumeCut z).head ++
      (if 3 ≤ z ∧ z.Prime then [z] else []) := by
    unfold OrdinaryParams.head volumeCut
    simp only [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
      decide_eq_true_eq]
  have eq (N z : ℕ) : volume N z = headVolume N (volumeCut z).head :=
    ((volumeCut z).head_volume N).symm
  constructor
  · rw [append, List.prod_append]
    split
    · rename_i hz
      simp only [List.prod_cons, List.prod_nil, mul_one]
      exact Nat.le_mul_of_pos_right _ hz.2.pos
    · simp
  intro N
  rw [eq N (z+1), eq N z, append, headVolume_append]
  have pos := headVolume_pos N (volumeCut z).head
    (fun p hp => ((volumeCut z).head_prime p hp).2)
  apply mul_le_of_le_one_right pos.le
  split
  · rename_i hz
    have hz' : (3 : ℝ) ≤ z := by exact_mod_cast hz.1
    simp only [headVolume, mul_one]
    unfold headFactor
    split
    · exact le_rfl
    · unfold localVolume
      exact (div_le_one (by linarith)).mpr (by linarith)
  · simp [headVolume]

private theorem volumeCut_compare {z w : ℕ} (h : z ≤ w) :
    (volumeCut z).head.prod ≤ (volumeCut w).head.prod ∧
      ∀ N : ℕ, volume N w ≤ volume N z := by
  induction w, h using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ => le_rfl⟩
  | succ w _ ih =>
    exact ⟨ih.1.trans (volumeCut_step w).1,
      fun N => ((volumeCut_step w).2 N).trans (ih.2 N)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
private theorem volumeCut_guard :
    2 ^ 128 < (volumeCut 104).head.prod ∧
      (3 / 20 : ℚ) ≤ fullVolumeQ (volumeCut 104).head := by
  decide +kernel

/-- A uniform lower bound on the actual product for all cuts through 104.
Primes dividing N can only increase this product. -/
theorem volume_lower_of_le_q248 (N : ℕ) {z : ℕ} (small : z ≤ 104) :
    (0.15 : ℝ) ≤ volume N z := by
  have fixed : ((3 / 20 : ℚ) : ℝ) ≤ (fullVolumeQ (volumeCut 104).head : ℝ) := by
    exact_mod_cast volumeCut_guard.2
  have full := fullVolumeQ_le_head N (volumeCut 104).head
    (fun p hp => ((volumeCut 104).head_prime p hp).2)
  rw [(volumeCut 104).head_volume N] at full
  have target : (0.15 : ℝ) = ((3 / 20 : ℚ) : ℝ) := by norm_num
  rw [target]
  exact (fixed.trans full).trans ((volumeCut_compare small).2 N)

/-- The checked level condition forces the cutoff below 104. -/
theorem OrdinaryParams.Valid.z_le_q248 {o : OrdinaryParams} (valid : o.Valid) :
    o.z ≤ 103 := by
  have hy : 0 < o.y := lt_of_lt_of_le (by decide : 0 < 3) (valid.z_min.trans valid.zy)
  have level : o.head.prod ≤ 2 ^ 128 :=
    (Nat.le_mul_of_pos_right _ (pow_pos hy 2)).trans valid.level
  by_contra! large
  have lower : (volumeCut 104).head.prod ≤ o.head.prod :=
    (volumeCut_compare (show 104 ≤ o.z by omega)).1
  exact (not_lt_of_ge (lower.trans level)) volumeCut_guard.1

/-- Uniform in N and in every validated ordinary cell. -/
theorem volume_lower_q248 (N : ℕ) {o : OrdinaryParams} (valid : o.Valid) :
    (0.15 : ℝ) ≤ volume N o.z :=
  volume_lower_of_le_q248 N (valid.z_le_q248.trans (by decide))

#print axioms volume_lower_of_le_q248
#print axioms OrdinaryParams.Valid.z_le_q248
#print axioms volume_lower_q248

end OnePlusTwoGRH
