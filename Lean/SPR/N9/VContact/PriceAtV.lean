import SPR.N9.VContact.Row
import SPR.N9.VContact.Pair
import SPR.N9.VContact.Volume
import SPR.N9.VContact.Late

/-!
# Joint chart and the second inequality in the coupled test
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

open VContact

def intensity := (1 - L.peak) / L.Z

theorem intensity_pos : 0 < L.intensity := div_pos (sub_pos.mpr L.peak_lt) L.Z_pos

theorem early_cut :
    L.intensity * L.x L.ξ / (1 + L.intensity * L.x L.ξ) <
      (L.ptr L.s - L.ptr L.v) / (L.ptr L.c - L.ptr L.v) := by
  refine low L.v1 L.low_high L.low_order ?_
  have h := L.at_bound one_pos le_rfl
  rw [one_mul] at h
  refine h.trans_eq ?_
  change L.Z / (L.Z + (1 - L.peak) * L.x L.ξ) = _
  rw [intensity,div_mul_eq_mul_div,one_add_div L.Z_pos.ne',div_div_eq_mul_div,one_mul]

theorem vp' : 0 < L.ptr L.v := one_div_pos.mpr L.xvp
theorem dp' : 0 < L.ptr L.d := one_div_pos.mpr L.xdp
theorem vx' : L.ptr L.v < L.ptr L.ξ := L.v1.trans ((one_lt_div L.xξp).mpr L.xξ1)
theorem xe' : L.ptr L.ξ < L.ptr L.η :=
  one_div_lt_one_div_of_lt L.xηp (L.xηb.trans L.xbξ)

/-- The same four positions that enter the descent enter this lower bound. -/
theorem fourth_charge (g : L.preferred) :
    (1 - L.ptr L.h) * (1 - L.ptr L.B) *
      (L.intensity * L.x L.ξ / (1 + L.intensity * L.x L.ξ)) *
      (1 + L.lag) * (1 + L.ptr L.d * L.lag / (1 - L.ptr L.d * L.x L.ξ)) <
    1 - L.ptr L.d := by
  have hu := L.Bd'.trans L.D1'
  have hc := pair (L.v1.trans L.low_high) L.low_order L.hB' hu L.vx' L.xe'
    L.high_pos L.volume_value (L.fourth_unit g)
  have hz := late L.dp' L.dv' L.v1 L.xηp (L.xηb.trans L.xbξ) L.xξ1
  have hp := mul_pos (sub_pos.mpr (L.hB'.trans hu)) (sub_pos.mpr hu)
  have hx := mul_pos L.intensity_pos L.xξp
  have hm := mul_pos (mul_pos hp (div_pos hx (add_pos one_pos hx))) (add_pos one_pos L.lag_pos)
  have hf := add_pos one_pos (div_pos (mul_pos L.dp' L.lag_pos)
    (sub_pos.mpr (mul_lt_one_of_nonneg_of_lt_one_right L.D1'.le L.xξp.le L.xξ1)))
  have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left L.early_cut hp)
    (add_pos one_pos L.lag_pos)
  exact lt_trans (mul_lt_mul ht hz.le hf (hm.trans ht).le) hc

end
end SPR.N9.Residues.Row
