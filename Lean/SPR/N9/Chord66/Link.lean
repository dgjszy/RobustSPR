import SPR.N9.Quartet.Rate

/-!
# Multiplicative control of a derivative by two readings
-/
namespace SPR.N9.Chord66
noncomputable section

open SPR.N8.Fourth (Rate)
open Quartet

/-- A comparison for a numerator and a denominator, keeping their rates
separate so that zeros away from u,v are harmless. -/
structure Link (u v β : ℝ) (f g : ℝ → ℝ) : Prop where
  fu : 0 < f u
  fv : 0 < f v
  gu : 0 < g u
  gv : 0 < g v
  mono : f v*g u ≤ f u*g v
  slope : ∃ a b, Rate v f a ∧ Rate v g b ∧
    2*(u-β)*(f u*g v - f v*g u) ≤ (v-β)*(v-u)*(f u*g v + f v*g u)*(b-a)

namespace Link
variable {u v β : ℝ} {f g r s : ℝ → ℝ}

private theorem compose {A B X Y P Q : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : 0 < X) (hy : 0 < Y) (hab : B ≤ A) (hxy : Y ≤ X)
    (he : β < u)
    (h : 2*(u-β)*(A-B) ≤ (v-β)*(v-u)*(A+B)*P)
    (k : 2*(u-β)*(X-Y) ≤ (v-β)*(v-u)*(X+Y)*Q) :
    2*(u-β)*(A*X-B*Y) ≤ (v-β)*(v-u)*(A*X+B*Y)*(P+Q) := by
  have hh := mul_le_mul_of_nonneg_right h
    (mul_pos (add_pos hx hy) (add_pos (mul_pos ha hx) (mul_pos hb hy))).le
  have hk := mul_le_mul_of_nonneg_right k
    (mul_pos (add_pos ha hb) (add_pos (mul_pos ha hx) (mul_pos hb hy))).le
  apply le_of_mul_le_mul_left _ (mul_pos (add_pos ha hb) (add_pos hx hy))
  have hw := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hxy))
    (mul_nonneg (sub_nonneg.mpr he.le)
      (sub_nonneg.mpr (mul_le_mul hab hxy hy.le ha.le)))
  linarith only [hh,hk,hw]

theorem mul (h : Link u v β f g) (k : Link u v β r s) (he : β < u) :
    Link u v β (fun t => f t*r t) (fun t => g t*s t) := by
  refine ⟨mul_pos h.fu k.fu,mul_pos h.fv k.fv,mul_pos h.gu k.gu,mul_pos h.gv k.gv,?_,?_⟩
  · rw [mul_mul_mul_comm,mul_mul_mul_comm (f u)]
    exact mul_le_mul h.mono k.mono (mul_pos k.fv k.gu).le (mul_pos h.fu h.gv).le
  obtain ⟨a,b,ha,hb,hp⟩ := h.slope
  obtain ⟨c,d,hc,hd,hq⟩ := k.slope
  refine ⟨_,_,ha.mul hc,hb.mul hd,?_⟩
  rw [mul_mul_mul_comm (f u),mul_mul_mul_comm (f v),
    show b+d-(a+c) = b-a+(d-c) by ring]
  exact compose (mul_pos h.fu h.gv) (mul_pos h.fv h.gu)
    (mul_pos k.fu k.gv) (mul_pos k.fv k.gu) h.mono k.mono he hp hq

end Link

end
end SPR.N9.Chord66
