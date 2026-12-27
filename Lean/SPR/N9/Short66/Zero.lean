import SPR.N9.Short66.Slack

/-!
# Reading the constant coefficient and bounding the two late factors
-/
namespace SPR.N9.Short66
noncomputable section

open Twin66 Twin66.Gaps
variable {G : Gaps} (S : Source G)

include S

theorem zeroWidth :
    (G.V-G.A)*(G.V+G.X)*(G.V+G.Y)*(1+G.V*G.i) ≤
      (G.V-G.d)*G.V*(1+G.a*G.V)*(1+G.V*G.q) := by
  have hx : 0 ≤ G.width (-G.V) := by
    rw [S.expansion]
    simpa using S.h₀
  have h₁ := mul_le_mul_of_nonneg_right (sub_le_sub_left G.bA.le G.V)
    (mul_pos (mul_pos (add_pos G.vp G.xp) (add_pos G.vp G.yp))
      (add_pos one_pos (mul_pos G.vp G.ip))).le
  have h₂ := mul_le_mul_of_nonneg_left ((Ro S.toCoeffs).trans G.op).le
    (mul_pos (mul_pos (sub_pos.mpr G.dv) G.vp) (add_pos one_pos (mul_pos G.vp G.qp))).le
  unfold Gaps.width at hx
  unfold R at h₂
  linarith only [hx,h₁,h₂]

theorem product :
    (1+G.V*G.q)*(1+G.V*G.w) ≤ (1+G.V*G.i)*(1+budget S*G.V/2)^2 := by
  let d := G.q-G.i
  have hd : 0 < d := sub_pos.mpr G.iq
  have he : 1+G.V*G.q ≤ (1+G.V*G.i)*(1+G.V*d) := by
    have h := mul_pos (mul_pos G.vp G.ip) (mul_pos G.vp hd)
    unfold d at *
    linarith only [h]
  have hw := G.wp
  have hv := G.vp
  have hb : d+G.w ≤ budget S := by unfold d; linarith only [left_over S,hw]
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (add_pos one_pos (mul_pos G.vp G.ip)).le
  apply le_trans _ (pow_le_pow_left₀ (by positivity : 0 ≤ 1+(d+G.w)*G.V/2)
    (by linarith only [mul_le_mul_of_nonneg_right hb hv.le] :
      1+(d+G.w)*G.V/2 ≤ 1+budget S*G.V/2) 2)
  linarith only [sq_nonneg (G.V*(d-G.w))]

theorem low_bound : G.low ≤ (1+G.a*G.V)*(1+budget S*G.V/2)^2 := by
  have hv := G.vp
  have hd := sub_pos.mpr G.dv
  have ha := G.ap
  have hi := G.ip
  have hw := G.wp
  apply le_of_mul_le_mul_right _ (show 0 < 1+G.V*G.i by positivity)
  rw [low]
  rw [div_mul_eq_mul_div,div_le_iff₀ hv]
  simp only [div_mul_eq_mul_div]
  rw [div_le_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right (zeroWidth S)
      (by positivity : 0 ≤ 1+G.V*G.w),
    mul_le_mul_of_nonneg_left (product S) (by positivity : 0 ≤ (G.V-G.d)*G.V*(1+G.a*G.V))]

end
end SPR.N9.Short66
