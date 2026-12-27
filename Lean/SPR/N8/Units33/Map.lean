import SPR.N8.Units33.Bounds

/-!
# Transport of the gain, angle and two - pole function
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

variable {u : ℝ} (p : Pivot B u)

include p


omit H p in
theorem ratio (a b c d s : ℝ) (hs : 0 < s) :
    a / s * (b / s) / (c / s * (d / s)) = a * b / (c * d) := by
  rw [div_mul_div_comm, div_mul_div_comm, div_div_div_cancel_right₀ (mul_pos hs hs).ne']

omit H p in
theorem gain (a b c d e f g s : ℝ) (hs : 0 < s) :
    a / s * (b / s) * (c / s) * (d / s) / (e / s * (f / s) * (g / s)) =
    a * c * b * d / (e * f * g) / s := by
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  rw [div_div_eq_mul_div, div_mul_eq_div_div, div_mul_eq_div_div]
  field_simp

theorem tail_U (t : ℝ) : (B.tail u).U (B.atCoord u t) = B.U t := by
  change B.U (B.back u _) = B.U t
  rw [H.coord_back p]

theorem tail_χ (t : ℝ) :
    (B.tail u).χ (B.atCoord u t) = B.U t * (B.W u / B.G) := by
  rw [Tail33.Frame.χ, H.tail_U p]
  change B.U t / (B.G / B.W u) = _
  rw [div_div_eq_mul_div, mul_div_assoc]

theorem tail_f {t : ℝ} (ht : B.A < t) :
    (B.tail u).f (B.atCoord u t) = B.phi t := by
  have hs := H.scale_pos p
  have hp := H.Ap.trans ht
  have ha := sub_pos.mpr ht
  simp only [Tail33.Frame.f, Frame.tail, Frame.atCoord, Frame.phi, Frame.gap, Frame.prod]
  rw [← add_div, sub_add_cancel, ← sub_div (t - u), sub_sub_sub_cancel_right]
  field_simp
  ring

theorem tail_b (t : ℝ) : (B.tail u).b (B.atCoord u t) = B.oddRatio t := by
  have hs := H.scale_pos p
  simp only [Tail33.Frame.b, Frame.tail, Frame.atCoord, Frame.oddRatio, Frame.shift]
  rw [← add_div, sub_add_sub_cancel, ← add_div, sub_add_sub_cancel]
  field_simp

theorem tail_line (t : ℝ) :
    (B.tail u).line (B.atCoord u t) = B.response t * (B.W u / B.G) / B.scale u := by
  have hs := H.scale_pos p
  have hG := H.Gp
  simp only [Tail33.Frame.line, Frame.tail, Frame.atCoord, Frame.response, Frame.W,
    ← sub_div, sub_sub_sub_cancel_right]
  rw [gain _ _ _ _ _ _ _ _ hs, ratio _ _ _ _ _ hs]
  rw [mul_assoc B.G, mul_left_comm B.G, mul_div_cancel₀ _ hG.ne']
  ring

end Valid

end
end SPR.N8.Data33
