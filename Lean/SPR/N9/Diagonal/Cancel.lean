import SPR.N9.Diagonal.Scale
import SPR.N9.Diagonal.Negative

/-!
# The four factors that cancel in the opposite comparison
-/

namespace SPR.N9.Diagonal.Layout

open Polynomial Bands Ratio Normal

noncomputable section

variable (L : Layout)


theorem iu : L.i < L.u :=
  (L.valid.after true true 0 3 (by decide) (by decide) (by decide) (by decide)).trans L.su

theorem four_cancel {x : ℝ} (hx : 0 < x) :
    x*(x+L.p)^2*(x+L.q) < (x+L.w)*(x+L.ζ)^2*(x+L.z) := by
  have hc := L.valid.wpos 2 (by decide) (by decide)
  have hd := L.valid.wpos 4 (by decide) (by decide)
  have hj := L.valid.wpos 6 (by decide) (by decide)
  have hz := L.valid.wpos 8 (by decide) (by decide)
  have h₁ : shift x L.c L.d L.j L.z < shift x L.u L.w L.ζ L.z := by
    apply mul_lt_mul_of_pos_right _ (add_pos hx hz)
    exact strict_prod (strict_prod (add_lt_add_right L.cu x)
      (add_lt_add_right (L.dh.trans L.hw) x) (add_pos hx hc) (add_pos hx hd))
      (add_lt_add_right L.jζ x) (mul_pos (add_pos hx hc) (add_pos hx hd)) (add_pos hx hj)
  have h₂ : shift x L.i L.k L.n L.o < shift x L.u L.v L.ζ L.q :=
    four_lt (add_pos hx (L.valid.zpos _ _ _)) (add_pos hx (L.valid.zpos _ _ _))
      (add_pos hx (L.valid.zpos _ _ _)) (add_pos hx (L.valid.zpos _ _ _))
      (add_lt_add_right L.iu x) (add_lt_add_right L.kv x) (add_lt_add_right L.nζ x)
      (add_lt_add_right L.oq x)
  have h := (L.neg_odd hx).trans (strict_prod h₁ h₂ (shift_pos hx hc hd hj hz)
    (shift_pos hx (L.valid.zpos _ _ _) (L.valid.zpos _ _ _) (L.valid.zpos _ _ _)
      (L.valid.zpos _ _ _)))
  have hh : x*(x+L.p)^2*(x+L.q) < (x+L.v)*(x+L.p)^2*(x+L.q) :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_add_of_pos_right x L.m₂.pos)
      (sq_pos_of_pos (add_pos hx L.pen.pos))) (add_pos hx L.final.pos)
  apply hh.trans
  apply lt_of_mul_lt_mul_right _
    (mul_pos (mul_pos (sq_pos_of_pos (add_pos hx L.m₁.pos)) (add_pos hx L.m₂.pos))
      (add_pos hx L.final.pos)).le
  unfold shift at h
  convert h using 1 <;> ring

theorem cubic : (L.S+L.w)*(L.S+L.ζ)^2 < 4*L.S^3 := by
  have h := mul_pos (sub_pos.mpr L.wζS) (sq_pos_of_pos (add_pos L.Sp (L.valid.zpos false true 3)))
  have h' := mul_nonneg (sq_nonneg (L.S-L.ζ))
    (show 0 ≤ 2*L.S+L.ζ by linarith only [L.Sp,L.jζ,L.yj,L.last.pos])
  change 0 < (L.S - (L.w+L.ζ)) * (L.S+L.ζ)^2 at h
  linarith only [h,h']

theorem cap : (L.S+L.p)^2 * L.q < 4*L.S^2 * L.z := by
  have h := (L.four_cancel L.Sp).trans (mul_lt_mul_of_pos_right L.cubic
    (add_pos L.Sp (L.final.pos.trans L.qz)))
  have h' : (L.S+L.z)*L.q < (L.S+L.q)*L.z := by
    linarith only [mul_lt_mul_of_pos_left L.qz L.Sp]
  apply lt_of_mul_lt_mul_right _ (mul_pos L.Sp (add_pos L.Sp L.final.pos)).le
  have hh := mul_lt_mul_of_pos_right h L.final.pos
  have ht := mul_lt_mul_of_pos_left h' (show 0 < 4*L.S^3 by have := L.Sp; positivity)
  linarith only [hh,ht]

end
end SPR.N9.Diagonal.Layout

