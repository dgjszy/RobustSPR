import SPR.N9.FreeCross.Model

/-!
# Keep the actual distances in both coefficients of the intercept
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

open SPR.N8.Intersection
variable {V : View}

theorem Choice.left (H : V.Choice) :
    V.firstMass / (V.n - V.h) * H.model.a (V.n - V.h) = V.fromLeft V.n := by
  have hp := sub_pos.mpr V.hP
  have hq := sub_pos.mpr V.hQ
  have hn := sub_pos.mpr V.hn
  have hu := add_pos V.n_pos V.τp
  dsimp only [model,Model.a]
  rw [sub_add_sub_cancel,sub_add_sub_cancel]
  unfold fromLeft shift
  field_simp
  ring

theorem Choice.right (H : V.Choice) :
    V.lastMass / (V.l - V.n) * H.model.b = V.fromRight V.n := by
  have hp := sub_pos.mpr V.pl
  have hq := sub_pos.mpr V.ql
  have hn := sub_pos.mpr V.nl
  have hu := add_pos V.n_pos V.τp
  dsimp only [model,Model.b]
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  unfold fromRight shift
  field_simp
  ring

theorem Choice.cost (H : V.Choice) (c : ℝ) :
    c * V.firstMass / (V.n - V.h) * H.model.a (V.n - V.h)-
    c * V.lastMass / (V.l - V.n) * H.model.b = c * (V.center - V.M V.n) := by
  rw [mul_div_assoc,mul_div_assoc, mul_assoc,mul_assoc c _ H.model.b,
    H.left,H.right,V.splitValue V.hn V.nl,mul_sub]

theorem Choice.intercept (H : V.Choice) (c : ℝ) :
    c * V.lastMass / (V.l - V.n) * (1 - H.model.b)-
    c * V.firstMass / (V.n - V.h) * (1 - H.model.a (V.n - V.h)) = c * V.center := by
  have h : c * V.lastMass / (V.l - V.n) - c * V.firstMass / (V.n - V.h) = c * V.M V.n := by
    rw [V.m_eq V.n_pos V.hn.ne V.nl,← neg_sub V.n V.h,div_neg]
    ring
  linear_combination H.cost c + h

theorem mass_value {t : ℝ} (ht : 0 < t) (hh : V.h ≠ t) (hl : t < V.l) (c : ℝ) :
    c * V.firstMass / (V.n - t - (V.n - V.h)) + c * V.lastMass / (V.n - t + (V.l - V.n)) = c * V.M t := by
  rw [sub_sub_sub_cancel_left,add_comm (V.n - t),sub_add_sub_cancel,V.m_eq ht hh hl]
  ring


end SPR.N9.FreeRate.View
end
