import SPR.N9.Plane.M
import SPR.N9.Plane.Weight

/-!
# Recover the quartic cost exactly and cancel the positive denominator
-/
namespace SPR.N9.Plane
noncomputable section

open RatioCost Twin
namespace Link
variable (U : Link)

theorem debt_at (x : ℝ) :
    U.data.debt (x - 1) = RatioCost.debt U.P.B U.P.H U.P.δ x + U.P.V := by
  rw [Data.debt,Data.κ,Data.pi,RatioCost.debt]
  simp only [data,one_div_one_div,sum]
  rw [show 1 + U.P.δ + (x - 1) = x + U.P.δ by ring]
  ring

theorem charge_at :
    U.P.charge = U.data.p + U.data.r + (U.data.q - U.data.p) / (1 - U.data.ω) := by
  have hd := sub_pos.mpr U.data.decrease
  have hp := U.data.debt_pos U.data.pp
  have he : U.P.charge = U.data.p + U.data.r + U.data.debt U.data.p *
      (U.data.q - U.data.p) / (U.data.debt U.data.p - U.data.debt U.data.q) := by
    change U.P.charge = (U.P.X - 1) + (1 - U.P.V) + U.data.debt (U.P.X - 1) *
      (U.P.E - 1 - (U.P.X - 1)) / (U.data.debt (U.P.X - 1) - U.data.debt (U.P.E - 1))
    rw [U.debt_at,U.debt_at,sum,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    rfl
  rw [he,Data.ω,show 1 - U.data.debt U.data.q / U.data.debt U.data.p =
      (U.data.debt U.data.p - U.data.debt U.data.q) / U.data.debt U.data.p by
        rw [sub_div,div_self hp.ne']]
  field_simp

theorem fourth (h : U.P.Paid) :
    U.data.G * (U.data.z + U.data.r) *
        (U.data.p + U.data.r + (U.data.q - U.data.p) / (1 - U.data.ω)) <
      U.data.Y * (U.data.c + U.data.r) * (U.data.p + U.data.r) := by
  have hb := sub_pos.mpr U.P.b1
  have hh := sub_pos.mpr U.P.h1
  have he := U.βp
  rw [← U.charge_at,U.gain,U.cost]
  simp only [data,sum]
  field_simp
  linarith only [h.fourth]

theorem odd_power (h : Quartic U.P) :
    (1 + U.data.μ * U.data.p) ^ 4 * U.data.q * U.data.b * U.data.h ^ 2 <
    (U.data.q - U.data.p) * (U.data.p + U.data.b) * (U.data.p + U.data.h) ^ 2 := by
  have h₁ := U.δp
  have h₂ := add_pos (one_pos.trans U.P.x1) U.P.dp
  rw [Quartic,Twin.odd,Twin.odd,div_lt_div_iff₀ (pow_pos h₁ 4) (pow_pos h₂ 4)] at h
  simp only [data,sum,sub_sub_sub_cancel_right]
  rw [show 1 + 1 / (1 + U.P.δ) * (U.P.X - 1) =
      (U.P.X + U.P.δ) / (1 + U.P.δ) by field_simp; ring]
  field_simp
  linarith only [h]

end Link

end
end SPR.N9.Plane
