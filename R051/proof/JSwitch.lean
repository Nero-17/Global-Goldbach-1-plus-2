import JCore
import JOne
import JTwo

namespace Ideal51
open OnePlusTwoGRH

theorem switch (o l r : Release.RowBudget) (x y t u w N : ℕ)
    (h : Joined.test o l r x y t u w = true)
    (hl : Bound l.data) (hr : Bound r.data) (hN : x ≤ N) (hNy : N ≤ y) :
    T N o.ordinary.z o.ordinary.y / 2 ≤ normalizer N o.ordinary.z *
      ((Joined.price o x u w : ℝ) - 1 / 1000) := by
  simp only [Joined.test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hmain⟩, hcase⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hz,hy,hrz,hry,_,_,_,hlA,hla,hrA,hrb,hprice⟩ := hmain
  have hp := (Rat.cast_lt (K := ℝ)).mpr hprice
  push_cast at hp
  rw [← hz, ← hy]
  by_cases ht : t = 0
  · simp only [if_pos ht, decide_eq_true_eq] at hcase
    obtain ⟨hlo, hu, hcost⟩ := hcase
    have hc := (Rat.cast_le (K := ℝ)).mpr hcost
    push_cast at hc
    exact single l.data x N _ hl hlo hN (by omega) hp hc
  · simp only [if_neg ht, Bool.and_eq_true, decide_eq_true_eq] at hcase
    obtain ⟨⟨⟨hab,hax,_,_,hyb,_⟩, hx⟩, hy'⟩ := hcase
    have h1 := (Rat.cast_le (K := ℝ)).mpr hx
    have h2 := (Rat.cast_le (K := ℝ)).mpr hy'
    push_cast at h1 h2
    exact two l.data r.data N (l.data.B-1) (r.data.B-1) x y t _
      hl hr (hrz.trans hz.symm) (hry.trans hy.symm)
      hla (by omega) hrb (by omega) (hlA.trans_le hla)
      (hax.trans hN) (hNy.trans hyb) hab hp hN hNy h1 h2

end Ideal51

