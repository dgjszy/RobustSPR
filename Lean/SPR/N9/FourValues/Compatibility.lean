import SPR.N9.FourValues.Anchors

/-!
# The extra equation left by three double readings of a quartic

After matching two first jets the only possible correction is a multiple
of the two squared linear factors. The predicted value at the third site
must agree with the leading coefficient obtained from its derivative.
-/
namespace SPR.N9.FourValues.Jet
noncomputable section
open Polynomial

def predict (a b : Jet) (z : ℝ) :=
  a.y + (z-a.x)*a.d + (z-a.x)^2*(second a b + (z-b.x)*third a b)

theorem remainder {W : ℝ[X]} (h : W.natDegree ≤ 4) {x y : ℝ} (hxy : x < y) (z : ℝ) :
    W.eval z - predict (atPoly W x) (atPoly W y) z =
      (z-x)^2 * (z-y)^2 * W.coeff 4 := by
  rw [predict,second_eq h hxy,third_eq h hxy]
  simp only [atPoly,(expand h z).1,(expand h x).1,(expand h x).2]
  ring

def cost (a b c : Jet) := (c.y-predict a b c.x)/((c.x-a.x)^2*(c.x-b.x)^2)

theorem cost_eq {W : ℝ[X]} (h : W.natDegree ≤ 4) {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    cost (atPoly W x) (atPoly W y) (atPoly W z) = W.coeff 4 := by
  have hn : 0 < (z-x)^2 * (z-y)^2 :=
    mul_pos (pow_pos (sub_pos.mpr (hxy.trans hyz)) _) (pow_pos (sub_pos.mpr hyz) _)
  change (W.eval z - predict _ _ z)/((z-x)^2*(z-y)^2) = _
  rw [remainder h hxy,mul_div_cancel_left₀ _ hn.ne']

/-- Equality of the first two jets and the last value is sufficient. -/
theorem unique {W U : ℝ[X]} (h : W.natDegree ≤ 4) (g : U.natDegree ≤ 4)
    {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (ha : atPoly W x = atPoly U x) (hb : atPoly W y = atPoly U y)
    (hc : W.eval z = U.eval z) : W = U := by
  have he : W.coeff 4 = U.coeff 4 := by
    rw [← cost_eq h hxy hyz,← cost_eq g hxy hyz,ha,hb]
    unfold cost
    simp only [atPoly,hc]
  apply Polynomial.funext
  intro t
  have e := remainder h hxy t
  rw [ha,hb,he,← remainder g hxy t] at e
  exact sub_left_inj.mp e

end
end SPR.N9.FourValues.Jet

namespace SPR.N9.SixValues.Rows
noncomputable section
open Polynomial Shift FourValues

variable {D : Data} (R : Rows D)

theorem cost_eq : Jet.cost R.jw R.jv R.jq = (D.W false).coeff 4 := by
  rw [R.read_w,R.read_v,R.read_q]
  exact Jet.cost_eq (width_deg R.ok) R.wv R.vq

/-- A signed equality using the last value separately from its derivative. -/
theorem compatible : Jet.cost R.jw R.jv R.jq = Jet.fourth R.jw R.jv R.jq := by
  rw [R.cost_eq,R.read_w,R.read_v,R.read_q,Jet.top_eq (width_deg R.ok) R.wv R.vq]

/-- The exact leading coefficient has bounds from the
cubic and the constant sign. -/
theorem bounds :
    0 ≤ Jet.cost R.jw R.jv R.jq ∧
    2*(R.w.t+R.v.t)*Jet.cost R.jw R.jv R.jq ≤ Jet.third R.jw R.jv ∧
    -Jet.predict R.jw R.jv 0 ≤ R.w.t^2*R.v.t^2*Jet.cost R.jw R.jv R.jq := by
  rw [R.cost_eq,R.read_w,R.read_v,Jet.third_eq (width_deg R.ok) R.wv]
  refine ⟨R.ok.widths _ _,le_add_of_nonneg_left (R.ok.widths _ _),?_⟩
  have e := Jet.remainder (width_deg R.ok) R.wv 0
  rw [zero_sub,zero_sub,neg_sq,neg_sq,← coeff_zero_eq_eval_zero] at e
  rw [← e]
  linarith only [R.ok.widths false 0]

end
end SPR.N9.SixValues.Rows
