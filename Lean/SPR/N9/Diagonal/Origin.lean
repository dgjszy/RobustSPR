import SPR.N9.Diagonal.Square

/-!
# Relative constant terms and the two physical even scales
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


abbrev A := L.a * L.b * L.w * L.y
abbrev M := L.u * L.v * L.p * L.q

theorem Ap : 0 < L.A := mul_pos (mul_pos (mul_pos L.low.pos L.high.pos) L.late.pos) L.last.pos

theorem Mp : 0 < L.M := mul_pos (mul_pos (mul_pos L.m₁.pos L.m₂.pos) L.pen.pos) L.final.pos

theorem strict_prod {a b c d : ℝ} (h : a < b) (k : c < d) (ha : 0 < a) (hc : 0 < c) :
    a*c < b*d :=
  mul_lt_mul h k.le hc (ha.trans h).le

theorem AM : L.A < L.M := by
  have ha := L.ab.trans L.bu
  have hb := L.bu.trans L.uv
  have hw := L.wy.trans L.yp
  have hy := L.yp.trans L.pq
  exact strict_prod
    (strict_prod (strict_prod ha hb L.low.pos L.high.pos) hw
      (mul_pos L.low.pos L.high.pos) L.late.pos) hy
    (mul_pos (mul_pos L.low.pos L.high.pos) L.late.pos) L.last.pos

theorem start_left :
    (L.D.P false).eval 0 * L.F.eval 0 = L.B * L.g * L.A^2 := by
  have h := L.left_square 0
  simp only [Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero,zero_add,zero_sub,neg_mul,
    mul_neg,neg_neg] at h
  exact h

theorem start_right :
    (L.D.P false).eval 0 * L.F₀.eval 0 = L.B * L.m * L.M^2 := by
  have h := L.right_square 0
  simp only [Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero,zero_add,zero_sub,neg_mul,
    mul_neg,neg_neg] at h
  exact h

theorem mp : 0 < L.m := by
  have h : 0 < (L.D.P false).eval 0 * L.F₀.eval 0 :=
    mul_pos (L.valid.start _) (L.valid.initial _ _)
  rw [L.start_right] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_left h (sq_nonneg _)) L.Bp.le

theorem gp : 0 < L.g := by
  have h : 0 < (L.D.P false).eval 0 * L.F.eval 0 :=
    mul_pos (L.valid.start _) (L.valid.initial _ _)
  rw [L.start_left] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_left h (sq_nonneg _)) L.Bp.le

theorem relative : L.m * L.M^2 ≤ L.g * L.A^2 := by
  have he := L.valid.widths false 0
  rw [Data.W,coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero] at he
  have hx := mul_le_mul_of_nonneg_left (sub_nonneg.mp he) (L.valid.start false).le
  change (L.D.P false).eval 0 * L.F₀.eval 0 ≤ (L.D.P false).eval 0 * L.F.eval 0 at hx
  rw [L.start_left,L.start_right,mul_assoc L.B L.m,mul_assoc L.B L.g] at hx
  exact le_of_mul_le_mul_left hx L.Bp

theorem origin : L.m * L.M^2 =
    L.K false * ((L.r * L.s * L.h * L.l) * (L.α₀ * L.β₀ * L.γ₀ * L.ζ₀)) := by
  apply mul_left_cancel₀ L.Bp.ne'
  rw [← mul_assoc,← L.start_right,← mul_assoc,L.K_mul]
  unfold F₀
  rw [L.valid.weak_eval false,L.valid.edge_eval false false]
  simp only [zero_sub,neg_mul,mul_neg,neg_neg]
  exact mul_mul_mul_comm _ _ _ _

end
end SPR.N9.Diagonal.Layout

