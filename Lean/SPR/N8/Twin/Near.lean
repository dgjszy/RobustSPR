import SPR.N8.Twin.Rates
import SPR.N8.Twin.SeventhCoeff

/-!
# Removing the first even root from the small quadratic
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Neighbour

variable {S Q : ℝ[X]} {P : Data S Q} (F : Neighbour P)

def near (t : ℝ) := F.L.rate t-1/(t-P.r)-slope P.E t

theorem earlier : F.L.m < P.u := by linarith only [F.early,P.delta_pos]

theorem later : P.y < F.M.m := P.yd.trans_le F.late.after

theorem change_near :
    F.near P.u - F.near P.v ≤ (P.v - P.u)*
      (2 / ((P.u - F.L.m) * (P.v - F.L.m)) + 3 / ((P.u - P.r) * (P.v - P.r))) := by
  have h := P.ew.slope_change P.up P.uv
  have hh : 1/(P.u-P.r)-1/(P.v-P.r) = (P.v-P.u)/((P.u-P.r)*(P.v-P.r)) := by
    have := sub_pos.mpr P.ru
    have := sub_pos.mpr P.rv
    field_simp
    ring
  have hu := sub_pos.mpr F.earlier
  have hv := sub_pos.mpr (F.earlier.trans P.uv)
  have hz := sub_pos.mpr P.uv
  have ha : 1/(P.u*P.v) ≤ 1/((P.u-P.r)*(P.v-P.r)) :=
    one_div_le_one_div_of_le (mul_pos (sub_pos.mpr P.ru) (sub_pos.mpr P.rv))
      (mul_le_mul (sub_le_self _ P.rp.le) (sub_le_self _ P.rp.le)
        (sub_nonneg.mpr P.rv.le) P.up.le)
  have hb := mul_le_mul_of_nonneg_left ha hz.le
  have hc := mul_pos hz (one_div_pos.mpr (mul_pos hu hv))
  have hd := one_div_pos.mpr (mul_pos (sub_pos.mpr P.ru) (sub_pos.mpr P.rv))
  unfold near
  rcases le_or_gt 0 F.L.m with hm|hm
  · have ht := F.L.drop hm F.earlier P.uv
    have he := mul_pos hz hd
    simp only [div_eq_mul_inv] at h ht hh hb he ⊢
    linarith only [h,ht,hh,hb,he]
  · have ht := F.L.drop_left hm P.up P.uv
    simp only [div_eq_mul_inv] at h ht hh hb hc ⊢
    linarith only [h,ht,hh,hb,hc]

end Neighbour

end
end SPR.N8.Twin
