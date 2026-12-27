import SPR.N9.Low66.Value

/-!
# Use the derivative with the same coefficient expansion as the value
-/
namespace SPR.N9.Low66
noncomputable section

open Twin66 Twin66.Gaps Late66 Middle66
variable {G : Gaps} (S : Model G)

include S

theorem extra_pos : 0 < extra G := by
  have hp := G.dp
  have hi := G.ip
  have hu := sub_pos.mpr (G.iq.trans G.q1)
  have hv := sub_pos.mpr G.y1
  have hx := G.xp
  have hy := G.yp
  have he := G.ep
  have ht : 0 < G.X*(1+G.d)-G.e*(1-G.X) := by
    linarith only [ex S.toCoeffs,mul_pos he hx,mul_pos hp hx]
  have hs : 0 < G.d*(1-G.X*G.Y)+G.X+G.Y-2*G.X*G.Y := by
    have h := mul_lt_of_lt_one_right hx G.y1
    linarith only [h,G.xy,mul_pos hp (sub_pos.mpr (h.trans (G.xy.trans G.y1)))]
  unfold extra
  positivity

theorem core_lt :
    core G+(L₀ G+8*time G/5-C G)*value G < -xi G (L₀ G) := by
  have hd : G.d/(1+G.d) < time G := by
    rw [time,div_lt_div_iff₀ (add_pos one_pos G.dp) (add_pos one_pos G.vp)]
    linarith only [G.dv]
  have he : (2+G.d)/(1+G.d) = 2-G.d/(1+G.d) := by
    have := G.dp
    field_simp
    ring
  have hh := difference G
  rw [he] at hh
  rw [C,xi,Late66.star]
  linarith only [hh,div_pos (extra_pos S) (pow_pos (add_pos one_pos G.dp) 2),
    mul_lt_mul_of_pos_right hd (positive S)]

theorem at_z (h : testSign G) (hm : 0 ≤ xi G (L₀ G)) : core G < 0 := by
  linarith only [core_lt S,hm,mul_pos (sub_pos.mpr (delta_cap S h)) (positive S)]

theorem basic {a : ℝ} (ha : a < gamma G S.a₀) (hp : 0 ≤ a) : 0 < xi G (L₀ G) := by
  have h := mul_pos (pow_pos (mul_pos (sub_pos.mpr (Ra (G := G))) (sub_pos.mpr G.q1)) 2)
    (hp.trans_lt ha)
  exact pos_of_mul_pos_right (h.trans S.signed) S.pos.le

end
end SPR.N9.Low66
