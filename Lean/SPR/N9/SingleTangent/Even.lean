import SPR.N9.SingleScale.Volumes
import SPR.N8.Third.Tangent

/-!
# Retain the same tangent of the even width at two later arguments
-/
noncomputable section
namespace SPR.N9.SingleTangent
open SingleScale SPR.N8
variable (C : Pole44.Chart)

def slope := Middle.slope C.E C.τ
def fee := (C.a - C.τ) * slope C

theorem slope_nonneg : 0 ≤ slope C := (C.width true).slope_nonneg C.τp
theorem fee_nonneg : 0 ≤ fee C := mul_nonneg (sub_pos.mpr C.τa).le (slope_nonneg C)

theorem rise {t : ℝ} (ht : C.τ < t) (hh : 0 ≤ (C.F false).eval t) :
    (1 + (t - C.τ) * slope C) * (C.F true).eval C.τ < (C.F true).eval t := by
  have hp : 0 < C.E.eval C.τ := (C.width true).pos C.τ C.τp
  have hd : C.E.eval C.τ + (t - C.τ) * C.E.derivative.eval C.τ ≤ C.E.eval t :=
    Third.width_tangent (C.width true) C.τp (C.τp.trans ht)
  rw [C.evalE t] at hd
  have ha := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sub_pos.mpr ht).le (slope_nonneg C))
  refine (mul_lt_mul_of_pos_left C.first_spend ha).trans_le ?_
  rw [add_mul,one_mul,mul_assoc,slope,Middle.slope,div_mul_cancel₀ _ hp.ne']
  exact hd.trans (sub_le_self _ hh)

theorem at_i :
    (1 + (C.i - C.τ) * slope C) * (C.F true).eval C.τ < (C.F true).eval C.i :=
  rise C C.τi (by simp [C.evalF0])

theorem at_x :
    (1 + (C.x - C.τ) * slope C) * (C.F true).eval C.τ < (C.F true).eval C.x := by
  have hx := C.iu.trans (C.uv.trans (C.vd.trans C.dx))
  have hk := C.xβ.trans C.βk
  have hn := hk.trans (C.kγ.trans (C.γδ.trans C.δn))
  have ha := C.ατ.trans (C.τi.trans hx)
  apply rise C (C.τi.trans hx)
  rw [C.evalF0]
  exact (mul_pos (C.lp _ _) (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hx))
      (sub_neg.mpr hk)) (sub_neg.mpr hn))).le

end SPR.N9.SingleTangent
end
