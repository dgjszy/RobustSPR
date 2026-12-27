import SPR.N9.BothValues.Scales

/-!
# First scale from the cubic coefficient of the even difference
-/
namespace SPR.N9.BothValues
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SecantPins
open Terminal.Frame
variable (C : Layout)


theorem vk : C.v < C.k := C.vd.trans (C.dx.trans C.xk)
theorem yδ : C.y < C.δ := C.yj.trans (C.jp.trans (C.pN.trans C.Nδ))
theorem vπ : C.π < C.v := (πu C).trans C.uv
theorem kγ : C.k < C.γ := C.kY.trans C.Yγ
theorem αρ_pos : 0 < C.α := C.origin.trans C.ωα
theorem ρ_pos : 0 < C.ρ := (αρ_pos C).trans C.αρ

theorem even_scale : C.lead true true*(C.π*C.δ) < C.lead true false*(C.v*C.O) := by
  have hd := C.zero_v.trans (vδ C)
  have hp := πpos C
  have ho := hd.trans C.δO
  have hy := C.zero_v.trans (vY C)
  have hi := C.zero_u.trans C.ui
  have hc := ρ_pos C
  have h₁ : C.π*C.δ < C.v*C.O := mul_lt_mul_of_pos_of_nonneg' (vπ C) C.δO.le hd C.zero_v.le
  have h₂ : C.i*C.δ < C.v*C.O := mul_lt_mul_of_pos_of_nonneg' (iv C) C.δO.le hd C.zero_v.le
  have hs : (C.α+C.i+C.Y+C.O)*(C.π*C.δ) < (C.ρ+C.π+C.γ+C.δ)*(C.v*C.O) := by
    simp only [add_mul]
    apply add_lt_add
    · apply add_lt_add
      · apply add_lt_add
        · exact mul_lt_mul_of_pos_of_nonneg' C.αρ h₁.le (mul_pos hp hd) hc.le
        · linarith only [mul_lt_mul_of_pos_left h₂ hp]
      exact mul_lt_mul_of_pos_of_nonneg' C.Yγ h₁.le (mul_pos hp hd) (hy.trans C.Yγ).le
    linarith only [mul_lt_mul_of_pos_left (vπ C) (mul_pos ho hd)]
  apply lt_of_mul_lt_mul_right _ (add_pos (add_pos (add_pos (αρ_pos C) hi) hy) ho).le
  linarith only [mul_lt_mul_of_pos_left hs (C.lead_pos true true),
    mul_le_mul_of_nonneg_right (third C) (mul_pos C.zero_v ho).le]

def Z := 1/C.v
def rise (t : ℝ) := left t C.v - Z C
def drop (t : ℝ) := right t C.v + Z C

theorem Zpos : 0 < Z C := one_div_pos.mpr C.zero_v

theorem rise_pos {t : ℝ} (ha : 0 < t) (hb : t < C.v) : 0 < rise C t :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (sub_pos.mpr hb) (sub_lt_self _ ha))

theorem drop_pos {t : ℝ} (ha : C.v < t) : 0 < drop C t :=
  add_pos (right_pos ha) (Zpos C)

theorem rise_eq {t : ℝ} (ha : t < C.v) :
    rise C t = t/(C.v*(C.v-t)) := by
  have h := C.zero_v
  have h' := sub_pos.mpr ha
  unfold rise TwoPrices.left Z
  field_simp
  ring

theorem drop_eq {t : ℝ} (ha : C.v < t) :
    drop C t = t/(C.v*(t-C.v)) := by
  have h := C.zero_v
  have h' := sub_pos.mpr ha
  unfold drop TwoPrices.right Z
  field_simp
  ring

end
end SPR.N9.BothValues
