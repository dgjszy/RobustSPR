import SPR.N9.Roof.Early
import SPR.N9.Roof.Inside

/-!
# The seventh test uses the same ordinary width
-/

namespace SPR.N9.Roof

noncomputable section

open Polynomial SPR.N8 SPR.N8.Horizontal
open SPR.N9.Prism (Images)

open Infinity Projection

namespace View

variable {S Q : ℝ[X]} {P : Model S Q} {F : Frame} {C : Images F} (p : View P C)

include p

theorem purchase {J y : ℝ} (hl : F.s * F.mass < J) (hy : 0 < y) :
    y * P.weight F y 1 ≤ (y + F.s * P.G) * allotted F J y := by
  have hs := F.sp
  have hh := F.hp
  have ho := F.OP
  have hz := zero_lt_one.trans P.zp
  have hw := P.wp F
  have hp := p.charge hy.le zero_le_one (by positivity)
  simp only [mul_one] at hp
  have hq : P.weight F 1 0 ≤ 2*(F.f+F.h+F.k*(1+F.u*F.v)+F.s/2) := by
    linarith only [p.lead,mul_le_of_le_one_right hs.le
      (show P.G-P.T ≤ 1 by linarith only [P.gt,P.tp])]
  have ht : y+F.s*P.Z ≤ y+(F.s+J)/2 := by
    linarith only [mul_lt_mul_of_pos_left p.square_bound hs,hl]
  have hg := add_le_add_right (mul_le_mul_of_nonneg_left p.zo.le hs.le) y
  have hx := mul_le_mul_of_nonneg_right hq (show 0 ≤ y+F.h by positivity)
  have hr := mul_le_mul hx ht (by positivity) ((mul_pos hw (add_pos hy hh)).le.trans hx)
  have ha := mul_le_mul hr hg (by positivity)
    ((mul_pos (mul_pos hw (add_pos hy hh)) (add_pos hy (mul_pos hs hz))).le.trans hr)
  have hb := mul_le_mul_of_nonneg_right ha (show 0 ≤ (y+F.s)^4 by positivity)
  exact (mul_le_mul_of_nonneg_left (hp.trans hb) hy.le).trans_eq (by unfold allotted; ac_rfl)

theorem funds {J y : ℝ} (hl : F.s * F.mass < J) (hy : 0 < y) :
    checkpoint F J y := by
  have hs := F.sp
  have ht := P.tp
  have hg := P.gp
  have hh : 0 ≤ F.ceiling y 1 := mul_nonneg (mul_nonneg
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have he := p.identity (show y+F.s*1 ≠ 0 by positivity)
  simp only [mul_one] at he
  apply le_of_mul_le_mul_left _ (show 0 < y + F.s * P.G by positivity)
  rw [he,mul_add]
  refine add_le_add ?_ (p.purchase hl hy)
  have h₁ := mul_le_mul_of_nonneg_left (C.ceiling hy.le zero_le_one)
    (show 0 ≤ y+F.s*P.T by positivity)
  have h₂ : y+F.s*P.T ≤ (y+F.s*P.G)*((y+F.s)/y) := by
    rw [← mul_div_assoc,le_div_iff₀ hy]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs.le P.tt.le) hy.le,
      mul_pos (mul_pos hs hg) (add_pos hy hs)]
  exact h₁.trans ((mul_le_mul_of_nonneg_right h₂ hh).trans_eq (by ac_rfl))
end View
end
end SPR.N9.Roof

