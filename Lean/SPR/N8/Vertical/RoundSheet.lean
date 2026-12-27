import SPR.N8.Vertical.Distances
import SPR.N8.Vertical.ComplexNorm
import SPR.N8.Vertical.Disk

/-!
# Bounding the two spectra on the same circle
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Infinity Projection
open Horizontal (node Frame quadAt)

namespace Mapped

variable {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)

include p

variable {b : ℝ} {t : ℂ} (r : Round P.c P.d F.s b t)

omit p in
private theorem distribute (d a b c e f : ℝ) :
    d ^ 4 * (f * (a * b * c * e)) = f * (d * a * (d * b) * (d * c) * (d * e)) := by ring

include r

theorem low :
    S.eval P.d * (b ^ 4 * (b ^ 2 + F.f ^ 2) * (b ^ 2 + F.h ^ 2)) ≤
      (b ^ 2 + F.s ^ 2) ^ 4*‖aeval t S‖ := by
  rw [P.norm₀,distribute,r.linear_sq (P.ac.trans P.cd).ne,
    r.linear_sq (P.bc.trans P.cd).ne,r.linear_sq P.toLayout.dw.ne',
    r.linear_sq P.dy.ne',p.w,p.y,P.first,line,mul_pow,mul_pow,mul_pow]
  have ha : b^2 ≤ b^2+(F.s*Horizontal.chi P.c P.d P.a)^2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  have hb : b^2 ≤ b^2+(F.s*Horizontal.chi P.c P.d P.b)^2 :=
    le_add_of_nonneg_right (sq_nonneg _)
  have he := P.positive
  have hx := mul_le_mul_of_nonneg_left ha (sq_nonneg (P.a-P.d))
  have hy := mul_le_mul_of_nonneg_left hb (sq_nonneg (P.b-P.d))
  have ht := mul_le_mul hx hy (by positivity) (by positivity)
  have hn := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht
      (show 0 ≤ (P.w-P.d)^2*(b^2+F.f^2) by positivity))
    (show 0 ≤ (P.y-P.d)^2*(b^2+F.h^2) by positivity)) he.le
  refine le_trans (le_of_eq ?_) hn
  rw [show b^4 = b^2*b^2 by ring]
  simp only [mul_assoc,mul_comm,mul_left_comm]

theorem high (h : Early P.toLayout Q) (hm : P.b < P.M.m) :
    (b ^ 2 + F.s ^ 2) ^ 4*‖aeval t Q‖ ≤ S.eval P.d *
      ((b ^ 2 + (F.u * F.k) ^ 2) * (b ^ 2 + (F.v * F.k) ^ 2) *
        (b ^ 2 + F.s ^ 2) * (b ^ 2 + F.h ^ 2)) := by
  have h₁ := r.qbound P.early_center.le p.first
  have h₂ := r.qbound (P.bp.trans hm).le p.second
  have hh : F.s*C.e ≤ F.s := mul_le_of_le_one_right F.sp.le (p.upper h).2.1
  have hl := h₁.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (pow_le_pow_left₀ (mul_pos F.sp C.ep).le hh 2) (b^2)) p.first.dp.le)
  have hg := h₂.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (pow_le_pow_left₀ (mul_pos F.sp C.gp).le (p.late h).le 2) (b^2)) p.second.dp.le)
  rw [P.norm₁,distribute,r.linear_sq P.ud.ne,r.linear_sq P.vd.ne,
    p.u,p.v,even_two.neg_pow,even_two.neg_pow,P.same_d,P.ordered_factor]
  have ht := P.pos
  have ha := p.first.dp
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hg
      (by positivity) (by positivity)) ht.le) (le_of_eq ?_)
  simp only [mul_assoc,mul_comm,mul_left_comm]

end Mapped

end
end SPR.N8.Vertical
