import SPR.N9.Low66.Dot

/-!
# Both lower estimates on the physical odd-width value
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

theorem value_eq (G : Gaps) : value G =
    (1+G.e/(1+G.d))*(1-G.i)*(1-G.X)*(1-G.Y)-(G.a-G.R)*(1-G.q) := by
  have hp := G.dp
  unfold value Gaps.width Gaps.R Gaps.e
  field_simp
  ring

include S

theorem positive : 0 < value G := by
  have he : 0 < G.width G.Y := by
      have h : G.width G.Y = G.a*(G.ω-G.Y)*(1-G.q*G.Y)*G.Y*(G.Y+G.d) := by
        unfold Gaps.width
        ring
      have hh := sub_pos.mpr ((mul_lt_of_lt_one_right G.qp G.y1).trans G.q1)
      rw [h]
      exact mul_pos (mul_pos (mul_pos (mul_pos G.ap (sub_pos.mpr G.yo)) hh) G.yp)
        (add_pos G.yp G.dp)
  exact div_pos (he.trans_le (Gaps.monotone S.toCoeffs (add_pos G.vp G.yp).le G.y1.le))
      (add_pos one_pos G.dp)


theorem quartic : G.B*(1+G.V)^3 ≤ value G := by
  have hv := add_pos G.vp one_pos
  rw [value,S.expansion,le_div_iff₀ (add_pos one_pos G.dp)]
  linarith only [S.h₀,mul_nonneg S.h₁ hv.le,mul_nonneg S.h₂ (sq_nonneg (G.V+1)),
    mul_nonneg S.h₃ (pow_nonneg hv.le 3),
    mul_nonneg (mul_nonneg G.Bp (pow_nonneg hv.le 3)) (sub_nonneg.mpr G.dv.le)]

theorem bottom : G.B ≤ value G := le_trans
  (le_mul_of_one_le_right G.Bp (one_le_pow₀ (le_add_of_nonneg_right G.vp.le))) (quartic S)

theorem top : value G < 1-G.Y := by
  have hx := sub_pos.mpr (G.xy.trans G.y1)
  have he := div_lt_self G.ep (lt_add_of_pos_right 1 G.dp)
  have h : (1+G.e/(1+G.d))*(1-G.X) ≤ 1 := by
    linarith only [mul_lt_mul_of_pos_right (he.trans (ex S.toCoeffs)) hx,sq_nonneg G.X]
  have hi := sub_pos.mpr (G.iq.trans G.q1)
  rw [value_eq]
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos hi (sub_pos.mpr G.y1)).le,
    mul_pos G.ip (sub_pos.mpr G.y1),mul_pos (sub_pos.mpr (Ra (G := G))) (sub_pos.mpr G.q1)]

end
end SPR.N9.Low66
