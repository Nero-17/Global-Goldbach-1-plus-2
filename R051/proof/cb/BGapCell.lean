import OnePlusTwoGRH.CellCert
import Mathlib.Tactic.FieldSimp

namespace OnePlusTwoGRH

/-- Retain the difference of the two certified prices in the weighted estimate. -/
def CellGap (d : CellData) : Prop :=
  GRH → ∀ N : ℕ, d.A ≤ N → N < d.B → Even N →
    normalizer N d.Z * ((d.ordinaryNum : ℝ) / d.ordinaryDen - (d.switchNum : ℝ) / d.switchDen) ≤
      G N d.Z

theorem cell_gap_of_cert {d : CellData} (cert : CellCert d) : CellGap d := by
  intro hGRH N hA hB heven
  have checked := cert.checked
  simp only [CellData.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hZ⟩, hZY⟩, hCube⟩, _⟩, _⟩, _⟩ := checked
  rw [mul_sub]
  exact (sub_le_sub (cert.ordinary hGRH N hA hB heven) (cert.switching N hA hB heven)).trans
    (weighted_balance pointwise_bound hZ hZY hCube hB)

theorem cell_gap_of_grh_bounds {d : CellData} (checked : d.check = true)
    (ordinary : OrdinaryBoundFor d) (switching : GRH → SwitchingBoundFor d) : CellGap d := by
  intro hGRH
  exact cell_gap_of_cert (d := d) ⟨checked, ordinary, switching hGRH⟩ hGRH

/-- The uniform price difference is tested by a natural-number comparison. -/
def CellGapCheck (d : CellData) : Prop :=
  d.Z ≤ 59 ∧ d.ordinaryDen * d.switchDen + 1000 * (d.switchNum * d.ordinaryDen) ≤
    1000 * (d.ordinaryNum * d.switchDen)

instance (d : CellData) : Decidable (CellGapCheck d) := by
  unfold CellGapCheck
  infer_instance

theorem CellGapCheck.price {d : CellData} (bound : CellGapCheck d)
    (ordinaryDen : 0 < d.ordinaryDen) (switchDen : 0 < d.switchDen) :
    (1 : ℝ) / 1000 ≤ (d.ordinaryNum : ℝ) / d.ordinaryDen - (d.switchNum : ℝ) / d.switchDen := by
  have ho : (0 : ℝ) < d.ordinaryDen := by exact_mod_cast ordinaryDen
  have hs : (0 : ℝ) < d.switchDen := by exact_mod_cast switchDen
  have cross : (d.ordinaryDen : ℝ) * d.switchDen + 1000 * ((d.switchNum : ℝ) * d.ordinaryDen) ≤
      1000 * ((d.ordinaryNum : ℝ) * d.switchDen) := by
    exact_mod_cast bound.2
  rw [le_sub_iff_add_le]
  field_simp [ho.ne', hs.ne']
  nlinarith only [cross]

theorem cell_uniform_gap_of_cert {d : CellData} (cert : CellCert d) (bound : CellGapCheck d)
    (hGRH : GRH) (N : ℕ) (hA : d.A ≤ N) (hB : N < d.B) (heven : Even N) :
    ∃ Z : ℕ, Z ≤ 59 ∧ normalizer N Z / 1000 ≤ G N Z := by
  have checked := cert.checked
  simp only [CellData.check, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨hApos, _⟩, _⟩, _⟩, _⟩, ho⟩, hs⟩, _⟩ := checked
  have positive := normalizer_pos (Z := d.Z) (hApos.trans_le hA)
  refine ⟨d.Z, bound.1, ?_⟩
  calc
    normalizer N d.Z / 1000 = normalizer N d.Z * (1 / 1000) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (bound.price ho hs) positive.le).trans
      (cell_gap_of_cert cert hGRH N hA hB heven)

theorem cell_uniform_gap_of_grh_bounds {d : CellData} (checked : d.check = true)
    (ordinary : OrdinaryBoundFor d) (switching : GRH → SwitchingBoundFor d)
    (bound : CellGapCheck d) (hGRH : GRH) (N : ℕ)
    (hA : d.A ≤ N) (hB : N < d.B) (heven : Even N) :
    ∃ Z : ℕ, Z ≤ 59 ∧ normalizer N Z / 1000 ≤ G N Z :=
  cell_uniform_gap_of_cert (d := d) ⟨checked, ordinary, switching hGRH⟩ bound hGRH N hA hB heven

#print axioms cell_gap_of_cert
#print axioms cell_uniform_gap_of_grh_bounds

end OnePlusTwoGRH
