import SPR.N9.Laurent.Quadratic

/-!
# A centre to the right of both late roots gives a short interval
-/

namespace SPR.N9.Laurent

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Twin (Pair quad)
open SPR.N8.Five (Layout Form)
open SPR.N8.Middle (Width)
open SPR.N8.Tail56 (Meter)

namespace Frame

variable (F : Frame)


/-- Formulate this at the original origin. A negative shift would cost
an extra term in the estimate of the quadratic at v. -/
theorem reserve (hs : F.Slow) (hq : F.B.v ^ 2 ≤ F.B.L.p) :
    2 * F.B.v * (F.B.L.m - F.B.v) * F.R.Y < (F.B.v - F.R.Y) * F.B.L.val F.B.v := by
  have ha := (F.R.middleOnly hs hq).2.2
  have he := mul_lt_mul_of_pos_right F.B.uv F.R.Lpos
  have hf := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right F.B.uv F.B.vpos) F.R.yPos
  unfold Pair.val quad at ha he ⊢
  linarith only [ha,he,hf]

theorem spacing (hs : F.Slow) (hq : F.B.v ^ 2 ≤ F.B.L.p) (hh : F.B.m < F.B.L.m) :
    F.R.Y < F.B.v ∧ 3 * (F.B.L.m - F.B.v) < F.B.v ∧
      2 * (F.B.L.m - F.B.v) ^ 2 < F.B.L.val F.B.v := by
  have ht := F.reserve hs hq
  have hp := sub_pos.mpr (F.B.vm.trans hh)
  have hv := sub_pos.mp (pos_of_mul_pos_left
    ((mul_pos (mul_pos (mul_pos two_pos F.B.vpos) hp) F.R.yPos).trans ht) F.R.Lpos.le)
  have ha : F.B.L.m - F.B.v < F.R.Y := by
    linarith only [F.center,F.I.yo,F.R.yLe]
  have hf : F.B.L.val F.B.v < F.B.v * F.R.Y := by
    have h₁ := F.R.radius.trans_le (mul_le_mul_of_nonneg_left
      (show F.I.Ω ≤ F.R.Y + F.B.v by linarith only [F.R.yLe]) F.B.ypos.le)
    have h₂ := mul_lt_mul_of_pos_left hv (sub_pos.mpr F.B.vy)
    unfold Pair.val quad
    linarith only [h₁,h₂,mul_lt_mul_of_pos_right (F.B.ym.trans hh) F.B.vpos]
  have hb := ht.trans (mul_lt_mul_of_pos_left hf (sub_pos.mpr hv))
  refine ⟨hv,?_,?_⟩
  · have he : 2 * (F.B.L.m - F.B.v) < F.B.v - F.R.Y := by
      apply lt_of_mul_lt_mul_left _ (mul_pos F.B.vpos F.R.yPos).le
      linarith only [hb]
    linarith only [he,ha]
  apply lt_of_mul_lt_mul_left _ F.B.vpos.le
  linarith only [ht,mul_lt_mul_of_pos_left ha (mul_pos F.B.vpos hp),
    mul_pos F.R.yPos F.R.Lpos]

end Frame

end
end SPR.N9.Laurent

