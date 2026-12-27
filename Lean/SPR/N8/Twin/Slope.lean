import SPR.N8.Twin.Contact
import SPR.N8.Twin.Ceiling

/-!
# Two consequences of the same tangent equation
-/

namespace SPR.N8.Twin

open Polynomial

noncomputable section

open Chord Middle

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

theorem bm : P.b < P.B.m := by linarith only [P.bx,P.xy,P.late]

theorem first_slope : 1 / P.b < 2 * (P.b - P.A.m) / P.A.val P.b := by
  rw [div_lt_div_iff₀ P.bp (P.both P.bp P.sb).1,Pair.val,quad]
  linarith only [P.small,pow_lt_pow_left₀ P.ab P.ap.le (show 2 ≠ 0 by decide)]

theorem late_slope : -(2 * (P.b - P.B.m) / P.B.val P.b) ≤ 2 / (P.B.m - P.b) := by
  rw [← neg_div,div_le_div_iff₀ (P.both P.bp P.sb).2 (sub_pos.mpr P.bm)]
  linarith only [P.B.lower (P.bp.trans P.bm).le P.b]

theorem common :
    1 / (P.c - P.b) < 2 / (P.u - P.b) + 2 / (P.v - P.b) + 4 / (P.b - P.a) + 2 / (P.B.m - P.b)-
      1 / (P.d - P.b) - 1 / (P.j - P.b) := by
  have ht : 4/P.b < 4/(P.b-P.a) :=
    div_lt_div_of_pos_left (by norm_num) (sub_pos.mpr P.ab) (sub_lt_self _ P.ap)
  linarith only [P.reading_b,P.first_slope,P.slope_d,P.late_slope,ht]

theorem basic :
    1 / (P.c - P.b) < 2 / (P.u - P.b) + 2 / (P.v - P.b) +
      4 / (P.v + P.k - 2 * P.b) + 5 / (P.b - P.a) := by
  have hd : 0 < P.v+P.k-2*P.b := by linarith only [P.bu,P.uv,P.vk]
  have hh : 2/(P.B.m-P.b) < 4/(P.v+P.k-2*P.b) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr P.bm) hd]
    linarith only [P.late,P.vx,P.ky]
  have ha : 4/(P.b-P.a) < 5/(P.b-P.a) :=
    div_lt_div_of_pos_right (by norm_num) (sub_pos.mpr P.ab)
  linarith only [P.common,hh,ha,one_div_pos.mpr (sub_pos.mpr P.bd),
    one_div_pos.mpr (sub_pos.mpr P.bj)]

theorem augmented {e : ℝ} (he : 0 < e) (hm : P.d + e ≤ P.B.m) :
    1 / (P.c - P.b) < 2 / (P.u - P.b) + 2 / (P.v - P.b) + 4 / (P.b - P.a)+
      1 / (P.k - P.b + 2 * e) - 1 / (P.W + (P.c - P.b)) := by
  have hd := sub_pos.mpr P.bd
  have hk := sub_pos.mpr (P.bx.trans P.xk)
  have hh : 2/(P.B.m-P.b)-1/(P.d-P.b) ≤ 1/(P.k-P.b+2*e) := by
    have ha : 2/(P.B.m-P.b) ≤ 2/(P.d-P.b+e) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hm])
    have hb : 2/(P.d-P.b+e)-1/(P.d-P.b) ≤ 1/(P.d-P.b+2*e) := by
      generalize P.d-P.b = z at hd ⊢
      field_simp
      linarith only [sq_nonneg e]
    have hc : 1/(P.d-P.b+2*e) ≤ 1/(P.k-P.b+2*e) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [P.ky,P.yd])
    linarith only [ha,hb,hc]
  have hj : 1/(P.W+(P.c-P.b)) ≤ 1/(P.j-P.b) :=
    one_div_le_one_div_of_le (sub_pos.mpr P.bj) (by linarith only [P.WJ])
  linarith only [hh,hj,P.common]

end Data

end
end SPR.N8.Twin
