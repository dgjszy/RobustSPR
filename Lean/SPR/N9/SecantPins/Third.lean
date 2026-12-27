import SPR.N9.SecantPins.Drop

/-!
# Read the third upper root on the same four-contact square
-/
namespace SPR.N9.SecantPins
noncomputable section

open Polynomial Relocate TwoPrices TwoPrices.Band SPR.N8 Filter Set
open Fourth (Rate)
open Terminal.Frame
variable (C : Layout)

def stride := C.γ-C.v
def thirdDemand := (C.F false).eval C.v * (-(C.H false).eval C.γ)

theorem kγ : C.k < C.γ := C.kY.trans C.Yγ
theorem γy : C.γ < C.y := C.γn.trans C.ny
theorem γN : C.γ < C.N := (γy C).trans ((yp C).trans C.pN)
theorem stride_pos : 0 < stride C := sub_pos.mpr C.vγ

theorem third_pos : 0 < thirdDemand C := by
  apply mul_pos (Fv_pos C)
  rw [neg_pos,C.Hplus]
  have hp := C.zero_v.trans C.vγ
  have hξ := (ξu C).trans (C.uv.trans C.vγ)
  exact mul_neg_of_pos_of_neg (C.lead_pos _ _) (mul_neg_of_pos_of_neg
    (mul_pos (mul_pos hp (sub_pos.mpr hξ)) (sub_pos.mpr (C.Kv.trans C.vγ)))
    (sub_neg.mpr (γN C)))

theorem third_eq :
    pressure C * (fac C C.γ)^2 =
      thirdDemand C * (grow C C.c C.γ * (-fall C C.d C.γ) * fall C C.j C.γ) := by
  have he := TwoPrices.Band.transfer C C.γ
  have hf : (C.F true).eval C.γ = 0 := by simp [C.Fplus]
  have hv : C.Vw.eval C.γ =
      C.Vw.eval C.v * (grow C C.c C.γ * fall C C.d C.γ * fall C C.j C.γ) := by
    rw [C.low,C.low,← grow_eq C (cv C) C.γ,← fall_eq C C.vd C.γ,
      ← fall_eq C (vj C) C.γ]
    ring
  rw [actual,hf,mul_zero,add_zero,hv] at he
  apply mul_left_cancel₀ C.Xpos.ne'
  unfold pressure thirdDemand
  linear_combination
    (C.H false).eval C.v * he -
    (C.H false).eval C.γ * (grow C C.c C.γ * fall C C.d C.γ * fall C C.j C.γ) *
      C.up_four.2.2

def thirdLoad := grow C C.ρ C.γ * (stride C * drive C - 1) * fall C C.y C.γ

theorem third_floor : thirdDemand C * thirdLoad C < pressure C * (fac C C.γ)^2 := by
  have hp := stride_pos C
  have h₁ : grow C C.ρ C.γ < grow C C.c C.γ :=
    add_lt_add_right (mul_lt_mul_of_pos_left (lt_left C.ρc (cv C)) hp) _
  have h₂ : stride C * drive C - 1 < -fall C C.d C.γ := by
    rw [fall,neg_sub]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left (below C) hp) _
  have h₃ : fall C C.y C.γ < fall C C.j C.γ :=
    sub_lt_sub_left (mul_lt_mul_of_pos_left (one_div_lt_one_div_of_lt
      (sub_pos.mpr C.vy) (sub_lt_sub_right C.yj _)) hp) _
  have hd : 0 < stride C * drive C - 1 := by
    have hh : 1 < stride C * right C.k C.v := by
      rw [TwoPrices.right,mul_one_div,one_lt_div (sub_pos.mpr (vk C))]
      exact sub_lt_sub_right (kγ C) _
    exact sub_pos.mpr (hh.trans_le (mul_le_mul_of_nonneg_left (le_max_left _ _) hp.le))
  have hy := falling C (γy C) C.vγ
  have hc := growing C (cv C) C.vγ
  rw [third_eq]
  apply mul_lt_mul_of_pos_left _ (third_pos C)
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h₁ hd) hy).trans
    ((mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h₂ hc) hy).trans
      (mul_lt_mul_of_pos_left h₃ (mul_pos hc (hd.trans h₂))))

end
end SPR.N9.SecantPins
