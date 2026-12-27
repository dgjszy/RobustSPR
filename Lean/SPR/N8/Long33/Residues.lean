import SPR.N8.Long33.Connect

/-!
# Identifying the two contributions to the intercept at n
-/

namespace SPR.N8.Tail33

noncomputable section

open Lane33

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem left_part : H.poles.A / H.poles.g * H.poles.aL = R.fromLeft R.n := by
  rw [Scene.Poles.aL, R.scene_U]
  change R.left / R.g * ((1 - R.g / (R.n + R.τ)) * R.P * R.Q / ((R.P + R.g) * (R.Q + R.g))) = _
  have h₁ := sub_pos.mpr H.hpt
  have h₂ := sub_pos.mpr H.hq
  have h₃ := sub_pos.mpr H.hn
  have hu := add_pos_of_pos_of_nonneg H.np H.τp
  rw [show R.P + R.g = R.p - R.h by unfold Frame.P Frame.g; ring,
    show R.Q + R.g = R.q - R.h by unfold Frame.Q Frame.g; ring]
  unfold Frame.fromLeft Frame.angle Frame.g Frame.P Frame.Q
  field_simp
  ring

theorem right_part :
    H.poles.b / R.scene.L * H.poles.aR = R.fromRight R.n := by
  rw [Scene.Poles.aR, R.scene_U, R.scene_L]
  change R.right / R.L * ((1 + R.L / (R.n + R.τ)) * R.P * R.Q / ((R.L - R.P) * (R.L - R.Q))) = _
  have h₁ := sub_pos.mpr H.pl
  have h₂ := sub_pos.mpr H.ql
  have h₃ := sub_pos.mpr H.nl
  have hu := add_pos_of_pos_of_nonneg H.np H.τp
  rw [show R.L - R.P = R.l - R.p by unfold Frame.L Frame.P; ring,
    show R.L - R.Q = R.l - R.q by unfold Frame.L Frame.Q; ring]
  unfold Frame.fromRight Frame.angle Frame.L Frame.P Frame.Q
  field_simp
  ring

theorem parts : H.poles.A / H.poles.g * H.poles.aL -
    H.poles.b / R.scene.L * H.poles.aR = R.intercept - R.M R.n := by
  rw [H.left_part, H.right_part, H.splitValue H.hn H.nl]

theorem recover : H.poles.b / R.scene.L * (1 - H.poles.aR) -
    H.poles.A / H.poles.g * (1 - H.poles.aL) = R.intercept := by
  have hn : H.poles.b / R.scene.L - H.poles.A / H.poles.g = R.M R.n := by
    rw [R.scene_L, Frame.M, ← neg_sub R.n R.h, div_neg]
    change R.right / (R.l - R.n) - R.left / (R.n - R.h) = _
    ring
  linarith only [hn, H.parts]

end Valid

end
end SPR.N8.Tail33
