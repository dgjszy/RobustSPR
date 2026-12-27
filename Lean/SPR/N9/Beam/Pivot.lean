import SPR.N9.Beam.Base
import SPR.N9.Beam.Identity

/-!
# The actual change of origin carries both comparison poles
-/

namespace SPR.N9.Beam

noncomputable section

open SplitGain Normal

namespace View

variable (P : View)


variable {x z : ℝ}

theorem inv_gap (hx : P.L.a < x) (hz : P.L.a < z) :
    P.inv x - P.inv z = P.p * (P.L.a - P.L.r) * (z - x) / ((x - P.L.a) * (z - P.L.a)) := by
  rw [inv,inv,div_sub_div _ _ (sub_pos.mpr hx).ne' (sub_pos.mpr hz).ne']
  congr 1
  ring

theorem inv_origin (hx : P.L.a < x) :
    P.inv x - P.O = P.p * (P.L.a - P.L.r) * x / ((x - P.L.a) * P.L.a) := by
  rw [inv,O,div_sub_div _ _ (sub_pos.mpr hx).ne' P.L.ap.ne']
  congr 1
  ring

theorem inv_loc (hx : P.L.a < x) (hz : P.L.r < z) :
    1 - P.loc z * P.inv x = (x - z) * (P.L.a - P.L.r) / ((x - P.L.a) * (z - P.L.r)) := by
  rw [mul_comm (P.loc z),eq_div_iff (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hz)).ne']
  exact P.linear_root hx hz

def factor :=
  P.p * (P.L.a - P.L.r) * (P.L.u - P.L.r) * (P.L.v - P.L.r) /
    (P.L.a * (P.L.c - P.L.r) * (P.L.d - P.L.a))

theorem factor_pos : 0 < P.factor :=
  div_pos (mul_pos (mul_pos (mul_pos P.pp (sub_pos.mpr P.L.ra)) (sub_pos.mpr P.L.ru))
    (sub_pos.mpr P.L.rv)) (mul_pos (mul_pos P.L.ap (sub_pos.mpr P.L.rc)) (sub_pos.mpr P.L.ad))

set_option maxHeartbeats 650000 in
-- Compare the two cleared coordinate representations with all offsets explicit.
theorem project (hx : P.L.v < x) :
    pivot P.O P.D P.C P.U (P.inv x) =
      P.factor * tilt P.L.c P.L.r P.L.u P.L.v P.L.d x := by
  have ha := P.av.trans hx
  have hv := P.inv_loc ha P.L.rv
  rw [P.loc_v,one_mul] at hv
  rw [pivot,D,C,U,P.inv_origin ha,P.inv_loc ha P.L.rc,P.inv_gap P.L.ad ha,
    P.inv_loc ha P.L.ru,hv,inv,factor,tilt,fraction]
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr P.L.ra
  have h₃ := sub_pos.mpr P.L.ru
  have h₄ := sub_pos.mpr P.L.rv
  have h₅ := P.pp
  have h₆ := sub_pos.mpr (P.L.uv.trans hx)
  have h₇ := sub_pos.mpr (P.L.rv.trans hx)
  have h₈ := sub_pos.mpr hx
  have h₉ := P.L.ap
  have h₁₀ := sub_pos.mpr P.L.rc
  have h₁₁ := sub_pos.mpr P.L.ad
  field_simp

end View

end
end SPR.N9.Beam

