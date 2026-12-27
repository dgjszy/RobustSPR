import SPR.N9.FreeLine.Angle

/-!
# Bound both secant losses using only squaring and positive lengths
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def dropAt (h : ℝ) := (V.ν * V.Q / V.q) / (1 + h * (1 - V.ν))
def bendAt (x : ℝ) := (V.ξ - V.Δ) / (V.Q * (1 + x) ^ 4)
def plain := (V.ξ - V.Δ) / (V.q - V.ξ)

theorem dropAt_eq {t : ℝ} (ht : V.src.v < t) :
    V.dropAt ((t - V.src.v) / V.unit) = V.src.firstLoss t := by
  rw [dropAt,V.νQ]
  have := V.src.vpos
  have := V.src.vpos.trans ht
  have := V.pos
  have := sub_pos.mpr V.src.zq
  have he : 1 + (t - V.src.v) / V.unit * (1 - V.ν) = t / V.src.v := by
    rw [mul_comm _ (1 - V.ν),← mul_div_assoc]
    field_simp
    rw [V.ν_unit]
    ring
  rw [he,firstLoss,firstLoss]
  field_simp

theorem drop_p : V.src.firstLoss V.src.p = V.dropAt (V.E / V.S) := by
  have h : V.P * V.Q = V.E / V.S := by
    rw [P,div_mul_eq_mul_div,V.TQ]
  rw [← h,V.PQ,V.dropAt_eq V.src.vp]

theorem drop_y : V.src.firstLoss V.src.y < V.dropAt V.E := by
  have he : V.dropAt V.E = V.src.firstLoss V.src.n := V.dropAt_eq V.src.vn
  rw [he]
  have hq := sub_pos.mpr V.src.zq
  exact div_lt_div_of_pos_left (mul_pos V.src.zpos (sub_pos.mpr V.src.vq))
    (mul_pos hq (V.src.vpos.trans V.src.vn)) (mul_lt_mul_of_pos_left V.src.ny hq)

theorem rise_lt : V.src.increment / V.unit < V.ξ - V.Δ := by
  rw [ξ,loc,Δ,← sub_div]
  exact div_lt_div_of_pos_right V.src.increment_lt V.pos

theorem plain_lt {t : ℝ} (ht : V.src.v ≤ t) : V.src.shapeLoss t < V.plain := by
  refine (V.src.shapeLoss_simple ht).trans ?_
  have he := sub_pos.mpr (V.src.ξv.trans V.src.vq)
  have h := div_lt_div_of_pos_right V.rise_lt (div_pos he V.pos)
  rw [div_div_div_cancel_right₀ V.pos.ne'] at h
  rw [plain,q,ξ,V.dist]
  exact h

theorem bend_lt {x t : ℝ} (hx : 0 ≤ x)
    (h : V.src.shapeLoss t ≤ V.src.increment / ((V.src.q - V.src.v) * (1 + x) ^ 4)) :
    V.src.shapeLoss t < V.bendAt x := by
  have he := mul_pos V.Qp (pow_pos (add_pos_of_pos_of_nonneg one_pos hx) 4)
  refine lt_of_le_of_lt h ?_
  have hh := div_lt_div_of_pos_right V.rise_lt he
  unfold Q at hh
  rw [div_mul_eq_mul_div,div_div_div_cancel_right₀ V.pos.ne'] at hh
  rw [bendAt,Q,div_mul_eq_mul_div]
  exact hh

theorem ep_limit {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 * V.S ≤ V.T) :
    V.ep < min V.plain (V.bendAt x) + V.dropAt (V.E / V.S) := by
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  rw [← V.drop_p]
  exact add_lt_add_left (lt_min (V.plain_lt V.src.vp.le)
    (V.bend_lt hx (V.src.eighth_square hx h))) _

theorem ey_limit {x : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ V.T) :
    V.ey < min V.plain (V.bendAt x) + V.dropAt V.E := by
  refine lt_of_le_of_lt (min_le_right _ _) ?_
  exact add_lt_add (lt_min (V.plain_lt V.src.vy.le)
    (V.bend_lt hx (V.src.seventh_square hx h))) V.drop_y


end SPR.N9.FreeUnit.Chart
end
