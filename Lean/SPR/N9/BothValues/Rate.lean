import SPR.N9.BothValues.ScalePrice

/-!
# The two true-axis prices enclose a strict interval
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


def cross (t : ℝ) := (t-C.η)*(C.O-t)/((t-C.ρ)*t)

theorem strip_pair (t : ℝ) :
    (C.F false).eval t * (C.H true).eval t =
      -(C.strip.eval t * ((t-C.η)*(C.O-t))) := by
  rw [C.strip_read,C.Fminus,C.Hminus]
  ring

theorem width_f (t : ℝ) :
    C.W true t = (C.F true).eval t - (C.F false).eval t := by
  simp only [Layout.W,Shift.Data.W,eval_sub,F,taylor_eval]

theorem width_h (t : ℝ) :
    C.W false t = (C.H true).eval t - (C.H false).eval t := by
  simp only [Layout.W,Shift.Data.W,eval_sub,Terminal.Frame.H,taylor_eval]

theorem residual : 0 < 1-fraction C := by
  rw [fraction,sub_pos,div_lt_one (Fv C)]
  exact sub_pos.mp ((width_f C C.v) ▸ (C.Wpos true C.zero_v) :
    0 < (C.F true).eval C.v - (C.F false).eval C.v)

theorem charge : firstRate C * (1-fraction C) = cross C C.v * (1+ratio C) := by
  have hv := C.zero_v
  have hr := sub_pos.mpr (ρv C)
  have hs := (C.minus C.v (iv C) (vk C)).ne
  have he := C.Wpos true C.zero_v
  have hh := up C
  have hf := Fv C
  rw [firstRate,← show (C.W true C.v) / (C.F true).eval C.v = 1-fraction C by
    rw [width_f,sub_div,div_self hf.ne',fraction],cross,ratio,width_h]
  field_simp
  linear_combination -((C.H true).eval C.v - (C.H false).eval C.v) * strip_pair C C.v

theorem Fy : (C.F true).eval C.y < 0 := by
  rw [C.Fplus]
  exact mul_neg_of_pos_of_neg (C.lead_pos _ _) (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (sub_pos.mpr ((ρv C).trans C.vy)) (sub_pos.mpr ((vπ C).trans C.vy)))
      (sub_pos.mpr (C.γn.trans C.ny))) (sub_neg.mpr (yδ C)))

theorem Hy : 0 < (C.H true).eval C.y := by
  rw [C.Hminus]
  exact mul_pos (C.lead_pos _ _) (mul_pos (mul_pos (mul_pos
    (sub_pos.mpr ((ωv C).trans C.vy)) (sub_pos.mpr (C.ηv.trans C.vy)))
      (sub_pos.mpr (C.kn.trans C.ny))) (sub_pos.mpr C.ny))

theorem rebate : lastRate C < cross C C.y := by
  have hp := mul_pos (sub_pos.mpr ((ρv C).trans C.vy)) C.zero_y
  have hs := C.far C.y C.ny
  have hw := C.Wpos true C.zero_y
  have hd := C.Wpos false C.zero_y
  have hl : -(C.H false).eval C.y < C.W false C.y := by
    rw [width_h]
    linarith only [Hy C]
  have hr : C.W true C.y < -(C.F false).eval C.y := by
    rw [width_f]
    linarith only [Fy C]
  rw [lastRate,cross,div_lt_div_iff₀ (mul_pos (mul_pos hs hp) hd) hp]
  have h := mul_lt_mul_of_pos_of_nonneg' hl hr.le hw hd.le
  linarith only [mul_lt_mul_of_pos_right h (mul_pos (Hy C) hp),
    congrArg (fun w => w * ((C.y-C.ρ)*C.y) * C.W false C.y) (strip_pair C C.y)]

end
end SPR.N9.BothValues
