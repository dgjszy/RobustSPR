import SPR.N8.GainPrice33.Seventh

/-!
# The required loss at the lowered y observation
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem gain_j :
    R.gainScene.j ≤ R.discount / R.O * (R.N * R.b R.n / (R.n - R.k)) := by
  have hn := H.np
  have hz := H.zp
  have hd := H.δp
  have ho := H.Op
  have ht := H.τp
  have hs : 0 < R.save := by unfold Frame.save; positivity
  apply le_trans _ (mul_le_mul_of_nonneg_left H.atN_unit.le (div_pos H.discount_pos ho).le)
  rw [Gain33.Scene.j, Gain33.Scene.k, Gain33.Scene.f, Gain33.Scene.den,
    R.gain_δ, R.gain_U, R.gain_n]
  change (R.n ^ 2 + R.n + 1) * R.save /
    (R.z * ((R.n + 2) * (R.n + R.τ) * (R.n * R.δ + 2 * R.τ * (R.δ + R.z)))) ≤ _
  unfold Frame.discount Frame.spend
  field_simp
  linarith only [H.capO]

theorem gain_loss (p : R.AtPi) (hy : 1 ≤ R.χ R.y) (hp : R.Y / R.γ < R.intercept) :
    R.D * R.gainScene.j < R.intercept - R.M R.n := by
  apply (mul_le_mul_of_nonneg_left H.gain_j H.Dp.le).trans_lt
  apply (H.gain_nth p hy).trans
  apply lt_trans _ H.step
  apply mul_lt_mul_of_pos_left _ H.stepPos
  exact sub_lt_sub_right ((div_lt_div_of_pos_left H.Yp H.γp H.γy).trans hp) _

end Valid

end
end SPR.N8.Tail33
