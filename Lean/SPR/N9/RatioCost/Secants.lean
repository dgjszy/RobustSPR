import SPR.N9.RatioCost.Grow
import SPR.N9.RatioCost.Cap

/-!
# A finite divided difference in place of the transformed second derivative
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Finite
variable {x y z r s t a : ℝ}

theorem Chain.long (C : Chain x y z r s t) : drop x z r t ≤ drop x y r s := by
  have h := C.bend
  have h₁ := C.left.diff
  have h₂ := C.right.diff
  have h₃ := sub_pos.mpr (C.left.xy.trans C.right.xy)
  unfold drop at h ⊢
  field_simp at h ⊢
  linarith only [h]

def slope (a x y r s : ℝ) := drop x y r s * scale a y s

theorem Pair.slope_pos (P : Pair x y r s) (ha : 0 ≤ a) (hu : a ≤ 1) :
    0 < slope a x y r s := mul_pos P.pos (larger hu ha P.yp P.y1 P.sp)

theorem Chain.slope_le (C : Chain x y z r s t) (ha : 0 ≤ a) (hu : a ≤ 1) :
    slope a x z r t ≤ slope a x y r s :=
  mul_le_mul C.long (C.right.order ha) (larger hu ha C.right.yp C.right.y1 C.right.sp).le
    C.left.pos.le

/-- Exact fourth-cost identity in the original affine abscissas. -/
theorem ratio (P : Cap) (h : Pair P.b P.p r s) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hx : (P.X - 1) * r = P.b) (hy : (P.Y - 1) * s = P.p) :
    (1 - a * (P.b - P.e)) / P.m / (P.p⁻¹ - a) =
      1 + (r / P.b) / slope a P.b P.p r s := by
  have hb := P.bp
  have hp := h.yp
  have he := P.inc
  have hm := P.pos
  have hr := h.rp
  have hs := h.sp
  have hd := h.diff
  have ht := sub_pos.mpr h.sr
  have hf := num hu h.yp h.y1
  have hg := den ha h.sp
  have hj : 0 < P.p⁻¹ - a := sub_pos.mpr
    (hu.trans_lt (one_lt_inv₀ hp |>.mpr h.y1))
  have hn := h.slope_pos ha hu
  rw [div_eq_iff hj.ne',div_eq_iff hm.ne']
  have hX : P.X = 1 + P.b / r := by rw [← hx,mul_div_cancel_right₀ _ hr.ne']; ring
  have hY : P.Y = 1 + P.p / s := by rw [← hy,mul_div_cancel_right₀ _ hs.ne']; ring
  unfold Cap.e Cap.m slope drop scale
  field_simp
  rw [hX,hY]
  field_simp
  ring

end Finite

end
end SPR.N9.RatioCost
