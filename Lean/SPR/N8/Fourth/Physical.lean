import SPR.N8.Fourth.Distances
import SPR.N8.Fourth.Growth

/-!
# From both physical contacts to a single normalized window
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Horizontal

variable {S Q : ℝ[X]} (P : Horizontal.Data S Q)

theorem physical (h : EndBound P.toLayout) : Nonempty Window := by
  let L := P.w-P.c
  let s := Real.sqrt (P.w-P.d)/Real.sqrt L
  have hl : 0 < L := sub_pos.mpr P.cw
  have hd := sub_pos.mpr P.toLayout.dw
  have hs : s^2 = (P.w-P.d)/L := by
    unfold s
    rw [div_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hl.le]
  have hu := norm_value P P.cu P.ud (by rw [P.second]; simp)
  have hv := norm_value P P.cv P.vd (by rw [P.second]; simp)
  have tc (t : ℝ) : P.c/L+(t-P.c)/L = t/L := by rw [← add_div]; ring
  refine ⟨⟨(P.c-P.a)/L,(P.c-P.b)/L,(P.c-P.α)/L,P.c/L,(P.u-P.c)/L,(P.v-P.c)/L,
    (P.d-P.c)/L,(P.y-P.c)/L,(P.j-P.c)/L,s,
    div_pos (sub_pos.mpr P.bc) hl,(div_lt_div_iff_of_pos_right hl).mpr (sub_lt_sub_left P.αb _),
    (div_lt_div_iff_of_pos_right hl).mpr (sub_lt_sub_left P.aα _),
    (div_lt_div_iff_of_pos_right hl).mpr (sub_lt_self _ P.ap),div_pos (sub_pos.mpr P.cu) hl,
    (div_lt_div_iff_of_pos_right hl).mpr (sub_lt_sub_right P.uv _),
    (div_lt_div_iff_of_pos_right hl).mpr (sub_lt_sub_right P.vd _),
    (div_lt_one hl).mpr (sub_lt_sub_right P.toLayout.dw _),
    (one_lt_div hl).mpr (sub_lt_sub_right P.wy _),
    (div_lt_div_iff_of_pos_right hl).mpr (sub_lt_sub_right P.yj _),
    div_pos (Real.sqrt_pos.mpr hd) (Real.sqrt_pos.mpr hl),?_,?_,norm_end P h,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [hs]
    field_simp
    unfold L
    ring
  · rw [← add_div,← add_div,div_lt_one hl]
    unfold L
    linarith only [Layout.outer P.gate]
  · rw [first]
    exact norm_price P
  · rw [first,last P hs]
    exact (div_le_div_iff_of_pos_right hl).mpr P.growth
  · rw [hu]
    exact mul_pos hl (pos P.dw P.up)
  · rw [hu,tc,div_div_eq_mul_div,mul_comm (4:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (cap P.dw P.dd P.up) hl.le
  · rw [hv,tc,div_div_eq_mul_div,mul_comm (4:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (cap P.dw P.dd P.vp) hl.le
  · rw [hu,hv]
    exact mul_le_mul_of_nonneg_left (anti P.dw P.dd P.up P.vp P.uv.le) hl.le

end
end SPR.N8.Fourth
