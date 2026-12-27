import SPR.N8.Join12.AtEta

/-!
# Odd width and the three bounds at the lower root
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

theorem odd_linear :
    B.G * ((B.A - B.η) * (B.N - B.η) + B.shift * (B.A - B.η) + B.shift * (B.N - B.η)) ≤
      B.g * (B.k - B.η) * (B.n - B.η) := by
  obtain ⟨b, c, d, hb, _, _, e⟩ := H.odd.translated B.η H.ηp.le
  have h₁ := e 1
  have h₂ := e 2
  have h₃ := e 3
  unfold Frame.D Frame.plus Frame.minus at h₁ h₂ h₃
  unfold Frame.shift
  linarith only [h₁, h₂, h₃, hb]

theorem ηN : B.η < B.N := H.ηi.trans (H.iA.trans (H.An.trans H.nN))

theorem estimate_one :
    B.θ * B.estimate.N * (B.estimate.i + B.estimate.ξ) < B.estimate.n := by
  have h := H.odd_linear
  have k := H.unitη_pos
  have hg := H.gp
  have ha := mul_pos H.Gp (mul_pos H.shift_pos (sub_pos.mpr (H.ηi.trans H.iA)))
  have hb := mul_pos H.Gp (mul_pos (sub_pos.mpr H.iA) (sub_pos.mpr H.ηN))
  unfold Frame.shift at h ha
  simp only [Frame.estimate, Frame.normη, Frame.θ]
  field_simp
  unfold Frame.unitη
  linarith only [h, ha, hb]

theorem estimate_two :
    B.θ * B.estimate.N * B.estimate.i < (1 - B.estimate.ξ) * (B.estimate.n - B.estimate.ξ) := by
  have h := H.pay_early H.ηp.le H.ex
  have k := H.unitη_pos
  have ha := mul_pos H.θpos (mul_pos (sub_pos.mpr H.iA) (sub_pos.mpr H.ηN))
  unfold Frame.shift at h
  simp only [Frame.estimate, Frame.normη]
  field_simp
  unfold Frame.unitη
  linarith only [h, ha]

theorem estimate_shift :
    B.estimate.ξ * (1 - B.estimate.ξ) <
      (1 - B.estimate.ξ - B.estimate.i) * (B.estimate.n - B.estimate.i) := by
  have h := H.jump_cost.trans_lt (mul_lt_mul_of_pos
    (show B.jump < B.k - B.i - B.shift by unfold Frame.jump;linarith only [H.iA])
    (sub_lt_sub_left H.iA B.n) H.jump_pos (sub_pos.mpr (H.iA.trans H.An)))
  unfold Frame.jump Frame.shift at h
  have k := H.unitη_pos
  simp only [Frame.estimate, Frame.normη]
  field_simp
  unfold Frame.unitη
  linarith only [h]

end Valid

end
end SPR.N8.Data33
