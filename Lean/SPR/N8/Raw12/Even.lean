import SPR.N8.Raw12.Move

/-!
# The linear coefficient of the translated even width
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

set_option maxHeartbeats 600000 in
-- Expand the product and the two ordinary coefficient gaps together.
theorem even_linear {t : ℝ} (ht : 0 ≤ t) (hr : t < B.ρ) :
    (B.π + B.ρ - 2 * t) * ((B.γ - t) * (B.δ - t)) < (B.i - 2 * t) * ((B.Y - t) * (B.O - t)) := by
  obtain ⟨b, c, d, hb, _, _, e⟩ := H.even.translated t ht
  have h₁ := e 1
  have h₂ := e 2
  have h₃ := e 3
  have hi := hr.trans H.ρi
  have ha := mul_pos (mul_pos (sub_pos.mpr hr) (sub_pos.mpr (hr.trans H.ρπ)))
    (add_pos (sub_pos.mpr (hi.trans H.iγ)) (sub_pos.mpr (hi.trans H.iδ)))
  have he := mul_nonneg (mul_nonneg ht (sub_pos.mpr hi).le)
    (add_pos (sub_pos.mpr (hi.trans H.iY)) (sub_pos.mpr (hi.trans H.iO))).le
  unfold Frame.E Frame.F Frame.L at h₁ h₂ h₃
  linarith only [h₁, h₂, h₃, hb, ha, he]

theorem even_far {t : ℝ} (ht : 0 ≤ t) (hr : t < B.ρ) :
    (B.π + B.ρ - 2 * t) * B.far t < B.i - 2 * t := by
  have hi := hr.trans H.ρi
  rw [Frame.far, ← mul_div_assoc, div_lt_iff₀
    (mul_pos (sub_pos.mpr (hi.trans H.iY)) (sub_pos.mpr (hi.trans H.iO)))]
  exact H.even_linear ht hr

theorem far_z : (B.π - B.z + (B.ρ - B.z)) * B.far B.z < B.i - B.z := by
  linarith only [H.even_far H.z0 H.zρ, H.z0]

theorem far_a : (B.π - B.a + (B.ρ - B.a)) * B.far B.a < B.i - B.z - 2 * (B.a - B.z) := by
  linarith only [H.even_far H.ap.le H.ar, H.z0]

end Valid

end
end SPR.N8.Data33
