import SPR.N9.Power66.Width

/-!
# From the power sum to the lower bound on the last root
-/
namespace SPR.N9.Power66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
open Set Low66 Cross.Cone
variable {G : Gaps} (S : Model G)

include S

theorem positive : 0 < xi G (L₀ G) := (Menu66.positive S).2

theorem rate_pos : 0 < Late66.star G (L₀ G) := by
  have hx := positive S
  rw [xi] at hx
  have hd : 0 ≤ dot G := div_nonneg (deriv_nonneg S) (add_pos one_pos G.dp).le
  exact pos_of_mul_pos_left (hd.trans_lt (sub_pos.mp hx)) (Low66.positive S).le

omit S in
theorem at_y (G : Gaps) :
    G.width G.Y = G.a*(G.ω-G.Y)*(1-G.q*G.Y)*G.Y*(G.Y+G.d) := by
  unfold Gaps.width
  ring

omit S in
theorem read (G : Gaps) :
    t₀ G*(G.Y+G.d) ≤ v G*(1+G.ℓ*G.d) := by
  have h := mul_lt_of_lt_one_right G.lp G.y1
  have hv := G.vp
  unfold t₀ v time
  field_simp
  linarith only [mul_pos (sub_pos.mpr G.dv) (sub_pos.mpr (h.trans G.l1))]

theorem late :
    2*(1-G.Y)*(G.ℓ-G.q)*(1+G.d)*xi G (L₀ G) ≤
      (1-G.q)^2*G.a*(G.ω-G.Y)*(1+G.ℓ*G.d) := by
  have ht := sum S
  have he : (1+G.d)*xi G (L₀ G) = Late66.star G (L₀ G)*G.width 1-deriv G.width 1 := by
    have := G.dp
    unfold xi value dot
    field_simp
  rw [←he,at_y] at ht
  have hp := sub_pos.mpr ((mul_lt_of_lt_one_right G.qp G.y1).trans G.q1)
  have hy := G.yp
  have hv := vp G
  have hq := sub_pos.mpr G.q1
  have hh := mul_le_mul_of_nonneg_left (read G)
    (mul_pos (mul_pos (mul_pos G.ap (sub_pos.mpr G.yo)) hp) G.yp).le
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hp hy) hv)
  unfold toll ratio at ht
  field_simp at ht
  linarith only [mul_le_mul_of_nonneg_left ht G.yp.le,mul_le_mul_of_nonneg_left hh (sq_nonneg (1-G.q))]

end
end SPR.N9.Power66
