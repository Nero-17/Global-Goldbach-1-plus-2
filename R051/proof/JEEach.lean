import OSet
import JENumeric
import BVolume

namespace Ideal51
open OnePlusTwoGRH

theorem each_price {N Z q v x : ℕ} (hx : 0 < x) (hxN : x ≤ N) (hv : 0 < v)
    (hvq : v ≤ q) (hz : 3 ≤ Z) (hz' : Z ≤ 59) (he : Even N)
    (hu : N < 4002000000000000000) :
    chargeWeight N Z (q^2) ≤ 2 * (normalizer N Z * ((215/3) * (1/(v:ℝ)^2 + 2/(x:ℝ)))) := by
  have hN : 0 < N := hx.trans_le hxN
  have hlog : Real.log (N : ℝ) ≤ 43 := by
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    have hn' : (N : ℝ) ≤ (2 : ℝ)^62 := by exact_mod_cast (show N ≤ 2^62 by omega)
    have h := Real.log_le_log hn hn'
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, Real.log_two_lt_d9]
  have hV : 3/20 ≤ volume N Z := by
    linarith only [volume_lower_of_le_q248 N (z := Z) (by omega)]
  have hf := fee_numeric (N := (N : ℝ)) (q := (q : ℝ)) (v := (v : ℝ)) (x := (x : ℝ))
    (by exact_mod_cast hx) (by exact_mod_cast hxN) (by exact_mod_cast hv)
    (by exact_mod_cast hvq) hV hlog
  refine (Ideal.chargeWeight_odd_r51 hN hz he (hv.trans_le hvq)).trans ?_
  unfold normalizer
  linarith only [hf]

end Ideal51
