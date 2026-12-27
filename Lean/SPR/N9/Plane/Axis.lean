import SPR.N9.Plane.Link

/-!
# The algebraic central price in distance coordinates
-/
namespace SPR.N9.Plane
noncomputable section

open RatioCost Twin
namespace Link
variable (U : Link)

theorem sum (x y : ℝ) : x - 1 + (1 - y) = x - y := by ring

theorem same_price : U.data.n = Twin.price U.P := by
  simp only [Data.n,data,Twin.price,sum,sub_sub_sub_cancel_right]

theorem product :
    U.data.a * (1 - U.data.n * (1 - U.data.h) +
      U.data.n * (1 - U.data.b) * (1 - U.data.t)) <
    U.data.b * U.data.t * (1 - U.data.n * (1 - U.data.h)) := by
  have h := cost_iff.mp U.joint.cost
  rw [U.same_price]
  simp only [data,sub_sub_cancel]
  rcases U.order with hh|hh
  · rwa [hh.1,hh.2] at h
  rw [hh.1,hh.2] at h
  linarith only [h]

theorem price_pos : 0 < 1 - U.data.n * (1 - U.data.h) := by
  rw [U.same_price]
  simp only [data,sub_sub_cancel]
  exact U.joint.pos

theorem gain : U.data.G = U.P.Q := by
  have ht := one_pos.trans U.P.e1
  simp only [Data.G,Data.lam,data,Panel.Q,Floor.Source.rate,
    show ∀ x : ℝ, 1 + (x - 1) = x from fun x => by ring,
    sub_sub_sub_cancel_right]
  field_simp
  ring

theorem cost : U.data.Y = (1 + U.P.δ) * (1 - U.P.D) /
    ((1 + U.P.β) * (1 - U.P.B) * (1 - U.P.H)) := by
  simp only [Data.Y,data,div_mul_eq_mul_div,div_div, mul_assoc]

theorem r_small (h : U.P.Paid) : U.data.a < U.data.b * U.data.h := h.first

theorem low_root (h : U.P.Paid) : U.data.lam * (1 - U.data.b) < U.data.b * (1 + U.data.p) := by
  have ht := h.inv
  have he := one_pos.trans U.P.e1
  have hb := U.P.bp
  have hx := one_pos.trans U.P.x1
  simp only [Data.lam,data,sub_sub_cancel,sub_sub_sub_cancel_right,
    show ∀ x : ℝ, 1 + (x - 1) = x from fun x => by ring]
  field_simp at ht ⊢
  linarith only [ht]

end Link

end
end SPR.N9.Plane
