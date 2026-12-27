import SPR.N9.FreePin.Sign

/-!
# An explicit multiplier with eight actual roots
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

def line (t : ℝ) : ℝ[X] := X - Polynomial.C t

def price := X*line C.ω*line C.α*line C.π*line C.K*line C.x*line C.Y*line C.γ

def trial (g : ℝ) := Polynomial.C (-g)*C.price

theorem price_eval (t : ℝ) : C.price.eval t =
    t*(t-C.ω)*(t-C.α)*(t-C.π)*(t-C.K)*(t-C.x)*(t-C.Y)*(t-C.γ) := by
  simp [price,line]

theorem trial_eval (g t : ℝ) : (C.trial g).eval t = -g*C.price.eval t := by
  rw [trial,eval_mul,eval_C]

theorem price_low {t : ℝ} (hl : C.α < t) (hu : t < C.π) : C.price.eval t < 0 := by
  have hω := C.ωα.trans hl
  have hK := hu.trans C.πK
  have hx := hK.trans C.Kx
  have hY := hx.trans (C.xk.trans C.kY)
  have hγ := hY.trans C.Yγ
  rw [C.price_eval]
  exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (C.origin.trans hω) (sub_pos.mpr hω)) (sub_pos.mpr hl))
      (sub_neg.mpr hu)) (sub_neg.mpr hK)) (sub_neg.mpr hx))
    (sub_neg.mpr hY)) (sub_neg.mpr hγ)

theorem price_high {t : ℝ} (hl : C.γ < t) : 0 < C.price.eval t := by
  have hY := C.Yγ.trans hl
  have hx := C.xk.trans (C.kY.trans hY)
  have hK := C.Kx.trans hx
  have hπ := C.πK.trans hK
  have hα := C.αz.trans (C.za.trans (C.aη.trans (C.ηπ.trans hπ)))
  have hω := C.ωα.trans hα
  rw [C.price_eval]
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (mul_pos (C.origin.trans hω) (sub_pos.mpr hω)) (sub_pos.mpr hα))
    (sub_pos.mpr hπ)) (sub_pos.mpr hK)) (sub_pos.mpr hx)) (sub_pos.mpr hY)) (sub_pos.mpr hl)

theorem price_mid {t : ℝ} (hl : C.π < t) (hu : t < C.K) : 0 < C.price.eval t := by
  have hx := hu.trans C.Kx
  have hY := hx.trans (C.xk.trans C.kY)
  have hα := C.αz.trans (C.za.trans (C.aη.trans (C.ηπ.trans hl)))
  have hω := C.ωα.trans hα
  rw [C.price_eval]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos
      (mul_pos (C.origin.trans hω) (sub_pos.mpr hω)) (sub_pos.mpr hα)) (sub_pos.mpr hl))
      (sub_neg.mpr hu)) (sub_neg.mpr hx)) (sub_neg.mpr hY)) (sub_neg.mpr (hY.trans C.Yγ))

end
end SPR.N9.FreePin.Layout
