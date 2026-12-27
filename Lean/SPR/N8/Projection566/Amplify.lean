import SPR.N8.Projection566.Pay

/-!
# Two monotone factors and the amplification of the first leg
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

def liftX := (1 - P.a * P.X) / (1 - P.e * P.X) * ((1 - P.c * P.X) / (1 - P.X))
def scale (R : ℝ) := (P.I - P.X) / (R - P.X)

theorem lift_eq : P.liftX =
    (1 + (1 - P.p) * (P.e * P.X) / (1 - P.e * P.X)) *
    (1 + (1 - P.c) * P.X / (1 - P.X)) := by
  have he := P.eX
  have hx := sub_pos.mpr P.X1
  rw [liftX, P.a_eq]
  field_simp
  ring

theorem lift_pos : 0 < P.liftX :=
  mul_pos (div_pos P.aX P.eX) (div_pos P.cX (sub_pos.mpr P.X1))

theorem scale_pos {R : ℝ} (h : P.X < R) : 0 < P.scale R :=
  div_pos (sub_pos.mpr P.XI) (sub_pos.mpr h)

theorem scale_eq {R : ℝ} (h : P.X < R) :
    P.scale R = 1 + (P.I - R) / (R - P.X) := by
  rw [scale, div_eq_iff (sub_pos.mpr h).ne', add_mul,
    div_mul_cancel₀ _ (sub_pos.mpr h).ne']
  ring

theorem boost_p : P.M ^ 2 * (P.liftX * P.scale P.D) / P.c < P.p := by
  apply lt_of_eq_of_lt _ P.boost
  unfold liftX scale
  ring

theorem boost_M : P.M ≤ √(P.p * P.c / (P.liftX * P.scale P.D)) := by
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (mul_pos P.lift_pos (P.scale_pos P.XD))]
  exact ((div_lt_iff₀ P.cp).mp P.boost_p).le

theorem actual_pay : P.alpha * P.scale P.D * P.Z < P.μ := by
  apply lt_of_eq_of_lt _ P.last_charge
  unfold alpha scale
  ring

theorem D_cost :
    P.X + (P.I - P.X) * P.alpha * P.Z / P.μ ≤ P.D := by
  have hh := P.actual_pay
  rw [scale] at hh
  rw [← le_sub_iff_add_le', div_le_iff₀ P.μp]
  have hv := sub_pos.mpr P.XD
  field_simp at hh
  linarith only [hh]

theorem I_cost {x d : ℝ} (hx : x ≤ P.X) (hd : P.D ≤ d) :
    P.I ≤ x + (d - x) * P.μ / (P.alpha * P.Z) := by
  have ha := mul_pos P.αp P.Zp
  have hs : P.alpha * P.Z ≤ P.μ := by
    apply le_trans _ P.actual_pay.le
    have hh : 1 ≤ P.scale P.D := (one_le_div (sub_pos.mpr P.XD)).mpr
      (sub_le_sub_right (P.DV.trans P.VI).le _)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right P.αp.le hh) P.Zp.le
  have he := P.D_cost
  rw [← le_sub_iff_add_le', div_le_iff₀ P.μp] at he
  rw [← sub_le_iff_le_add', le_div_iff₀ ha]
  linarith only [he, mul_le_mul_of_nonneg_right hd P.μp.le,
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hx)]

end Profile

end
end SPR.N8.Projection566
