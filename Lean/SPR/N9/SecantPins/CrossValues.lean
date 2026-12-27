import SPR.N9.SecantPins.Opposite

/-!
# Bound the two true-axis readings at the opposite contact
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def highH := C.lead false true * ((C.k-C.ω)*(C.k-C.η)*(C.k-C.v)*(C.n-C.v))
def lowF := C.lead true false * ((C.v-C.α)*(C.Y-C.k)*(C.O-C.k))

theorem kO : C.k < C.O := (kγ C).trans ((γy C).trans C.yO)
theorem kn : C.k < C.n := (kγ C).trans C.γn
theorem αv : C.α < C.v := (αu C).trans C.uv

theorem f_low : 0 < lowF C := mul_pos (C.lead_pos _ _) (mul_pos (mul_pos
  (sub_pos.mpr (αv C)) (sub_pos.mpr C.kY)) (sub_pos.mpr (kO C)))

theorem true_low : travel C * lowF C < (C.F false).eval C.x := by
  have hx := vx C
  have hi := sub_lt_sub_left (iv C) C.x
  have ha := sub_lt_sub_right hx C.α
  have hy := sub_lt_sub_left C.xk C.Y
  have ho := sub_lt_sub_left C.xk C.O
  have h₁ := mul_lt_mul_of_pos_right ha (sub_pos.mpr C.kY)
  have h₂ := mul_lt_mul_of_pos_left hy (sub_pos.mpr ((αv C).trans hx))
  have h₃ := mul_lt_mul_of_pos_right (h₁.trans h₂) (sub_pos.mpr (kO C))
  have h₄ := mul_lt_mul_of_pos_left ho (mul_pos (sub_pos.mpr ((αv C).trans hx))
    (sub_pos.mpr (C.xk.trans C.kY)))
  have hb : lowF C < Fbar C C.x := by
    have he := mul_lt_mul_of_pos_left (h₃.trans h₄) (C.lead_pos true false)
    unfold lowF Fbar
    linarith only [he]
  rw [F_at]
  exact (mul_lt_mul_of_pos_right hi (f_low C)).trans
    (mul_lt_mul_of_pos_left hb (sub_pos.mpr ((iv C).trans hx)))

theorem true_high : 0 < (C.H true).eval C.x ∧ (C.H true).eval C.x < highH C := by
  have hω := C.ωα.trans ((αv C).trans (vx C))
  have hη := C.ηv.trans (vx C)
  have h₁ := sub_pos.mpr hω
  have h₂ := sub_pos.mpr hη
  have h₃ := sub_pos.mpr C.xk
  have h₄ := sub_pos.mpr (C.xk.trans (kn C))
  rw [C.Hminus,← neg_sub C.k C.x,← neg_sub C.n C.x]
  simp only [mul_neg,neg_mul,neg_neg]
  refine ⟨mul_pos (C.lead_pos _ _) (mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄),?_⟩
  have growBoth {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : a < c) (hd : b < d) :
      a*b < c*d := (mul_lt_mul_of_pos_right hc hb).trans
        (mul_lt_mul_of_pos_left hd (ha.trans hc))
  apply mul_lt_mul_of_pos_left _ (C.lead_pos _ _)
  exact growBoth (mul_pos (mul_pos h₁ h₂) h₃) h₄
    (growBoth (mul_pos h₁ h₂) h₃
      (growBoth h₁ h₂ (sub_lt_sub_right C.xk _) (sub_lt_sub_right C.xk _))
      (sub_lt_sub_left (vx C) _)) (sub_lt_sub_left (vx C) _)

end
end SPR.N9.SecantPins
