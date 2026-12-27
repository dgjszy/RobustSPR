import SPR.N8.Units33.Order

/-!
# The five original equations after separating the early factors
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem Upos {t : ℝ} (ht : B.s < t) : 0 < B.U t :=
  div_pos (mul_pos (sub_pos.mpr (H.rs.trans ht)) (sub_pos.mpr ht))
    (mul_pos (sub_pos.mpr (H.cs.trans ht)) (sub_pos.mpr (H.xs.trans ht)))

theorem cv : B.c < B.v := H.ci.trans H.iv
theorem ξv : B.ξ < B.v := H.ξi.trans H.iv
theorem ηv : B.η < B.v := H.ηi.trans H.iv
theorem vN : B.v < B.N := H.vx.trans (H.xj.trans H.jN)
theorem xp' : B.x < B.p := H.xj.trans H.jp
theorem xl : B.x < B.l := H.xn.trans H.nl
theorem xq : B.x < B.q := H.xp'.trans (H.pN.trans (H.Nd.trans H.dq))
theorem ky : B.k < B.y := H.kn.trans H.ny
theorem xy : B.x < B.y := H.xn.trans H.ny
theorem Ay : B.A < B.y := H.Ak.trans H.ky
theorem yp' : B.y < B.p := H.yj.trans H.jp

set_option maxHeartbeats 1000000 in
-- Clear all physical root factors in the contact identity.
theorem read_v :
    B.response B.v = B.U B.v * ((B.v - B.i) / (B.v - B.A)) *
      (B.Y - B.v) * ((B.O - B.v) / (B.N - B.v)) := by
  have h₁ := sub_pos.mpr H.cv
  have h₂ := sub_pos.mpr H.ξv
  have h₃ := sub_pos.mpr H.Av
  have h₄ := sub_pos.mpr H.vN
  have h₅ := sub_pos.mpr (H.vx.trans H.xh)
  have h₆ := sub_pos.mpr (H.vx.trans H.xl)
  have e := H.atV
  unfold Frame.Q Frame.X Frame.L Frame.C Frame.plus at e
  unfold Frame.U Frame.response
  field_simp
  linarith only [e]

set_option maxHeartbeats 1000000 in
-- Clear all physical root factors in the contact identity.
theorem read_x :
    -B.response B.x = B.U B.x * B.oddRatio B.x * (B.x - B.i) *
      ((B.Y - B.x) / (B.k - B.x)) * ((B.O - B.x) / (B.n - B.x)) := by
  have h₁ := sub_pos.mpr (H.cv.trans H.vx)
  have h₂ := sub_pos.mpr (H.ξv.trans H.vx)
  have h₃ := sub_pos.mpr (H.ηv.trans H.vx)
  have h₄ := sub_pos.mpr H.xk
  have h₅ := sub_pos.mpr H.xh
  have h₆ := sub_pos.mpr H.xl
  have h₇ := sub_pos.mpr H.xn
  have hg := H.gp
  have hG := H.Gp
  have e := H.atX
  unfold Frame.S Frame.X Frame.L Frame.C Frame.minus at e
  unfold Frame.U Frame.response Frame.oddRatio Frame.θ
  field_simp
  linarith only [e]

end Valid

end
end SPR.N8.Data33
