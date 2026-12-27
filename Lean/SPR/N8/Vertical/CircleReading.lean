import SPR.N8.Vertical.RoundGap
import SPR.N8.Vertical.RoundSheet
import SPR.N8.Vertical.Full

/-!
# A single exact complex reading from the physical sheets
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

theorem circle (h : Early P.toLayout Q) (hm : P.b < P.M.m)
    (hs : P.q * Vertical.upper P.toLayout P.s < P.D.eval P.s)
    (hh : P.q * Vertical.upper P.toLayout P.h < P.D.eval P.h) {b : ℝ} (hb : 0 < b) :
    (p.data h hs hh).Circle b := by
  obtain ⟨t,r⟩ := round_exists P.c P.d F.s b F.sp
  have he := mul_le_mul_of_nonneg_left (P.norm_gap t)
    (show 0 ≤ (b^2+F.s^2)^4 by positivity)
  rw [mul_add] at he
  have hx := (p.low r).trans (he.trans (add_le_add (p.high r h hm) (p.gap_bound r hb)))
  have hl := mul_le_mul_of_nonneg_left (p.head h hm) P.pos_d.le
  have hu := mul_le_mul_of_nonneg_right hl
    (show 0 ≤ b*Real.sqrt (b^2+F.h^2)*(b^2+F.s^2)^2*Real.sqrt (b^2+F.s^2) by positivity)
  have ht := hx.trans (add_le_add le_rfl hu)
  rw [mul_assoc (S.eval P.d) (2*span F),← mul_add] at ht
  have h₁ := le_of_mul_le_mul_left ht P.pos_d
  simp only [mul_assoc] at h₁
  unfold Data.Circle
  simp only [mul_assoc]
  exact h₁

end Mapped

end
end SPR.N8.Vertical
