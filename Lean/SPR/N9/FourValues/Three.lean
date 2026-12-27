import SPR.N9.FourValues.Compatibility

/-!
# A cubic interpolant from two first jets

When the fixed coefficient is the constant term in the reciprocal
chart, divide by the positive position before using these identities.
-/
namespace SPR.N9.FourValues.Jet
noncomputable section
open Polynomial

variable {U : ℝ[X]} {x y z : ℝ}

/-- Divide the value and its derivative by the coordinate using the quotient rule. -/
def peel (a : Jet) : Jet := ⟨a.x,a.y/a.x,(a.d-a.y/a.x)/a.x⟩

theorem peel_mul (U : ℝ[X]) (hx : 0 < x) :
    peel (atPoly (X * U) x) = atPoly U x := by
  simp only [peel,atPoly,derivative_mul,derivative_X,one_mul,eval_add,eval_mul,eval_X,
    mul_div_cancel_left₀ _ hx.ne',add_sub_cancel_left]

theorem peel_div (h : U.coeff 0 = 0) (hx : 0 < x) :
    peel (atPoly U x) = atPoly U.divX x := by
  have he := X_mul_divX_add U
  rw [h,map_zero,add_zero] at he
  conv => lhs; rw [← he]
  exact peel_mul _ hx

/-- Four positive ordinary coefficients, two compatibility equations. -/
structure Three (a b c : Jet) : Prop where
  top : 0 < third a b
  two : (2*a.x+b.x)*third a b < second a b
  one : 0 < a.d-2*a.x*second a b+(a.x^2+2*a.x*b.x)*third a b
  constant : 0 < predict a b 0
  value : c.y = predict a b c.x
  slope : third a b = third a c

theorem three (h : U.natDegree ≤ 3) (hp : ∀ k ≤ 3, 0 < U.coeff k)
    (hxy : x < y) (hyz : y < z) :
    Three (atPoly U x) (atPoly U y) (atPoly U z) := by
  have h4 := h.trans (by decide : 3 ≤ 4)
  have ht := coeff_eq_zero_of_natDegree_lt (show U.natDegree < 4 from by omega)
  have he (t : ℝ) : predict (atPoly U x) (atPoly U y) t = U.eval t := by
    have e := remainder h4 hxy t
    rw [ht,mul_zero,sub_eq_zero] at e
    exact e.symm
  have h₃ := third_eq h4 hxy
  have h₂ := second_eq h4 hxy
  rw [ht,mul_zero,add_zero] at h₃ h₂
  constructor
  · rw [h₃]
    exact hp _ (by decide)
  · rw [h₂,h₃]
    exact lt_add_of_pos_left _ (hp 2 (by decide))
  · rw [h₂,h₃]
    change 0 < U.derivative.eval x - 2*x*_+(x^2+2*x*y)*_
    rw [(expand h4 x).2,ht]
    convert hp 1 (by decide) using 1
    ring
  · rw [he,← coeff_zero_eq_eval_zero]
    exact hp _ (by decide)
  · exact (he z).symm
  · rw [h₃,third_eq h4 (hxy.trans hyz),ht,mul_zero,add_zero]

end
end SPR.N9.FourValues.Jet
