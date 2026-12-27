import SPR.N9.Summit.Data

/-!
# The unreduced fourth cost and odd ratio survive the angle argument
-/
namespace SPR.N9.Summit
noncomputable section

open RatioCost Crest Twin
namespace Scene
variable (U : Scene)

open Plane
variable (hh : 1 / 2 < 1 - U.P.H)
theorem debt_at (x : ℝ) :
    (U.data hh).debt (x - 1) = RatioCost.debt U.P.B U.P.H U.P.δ x + U.P.V := by
  rw [Data.debt,Data.κ,Data.pi,RatioCost.debt]
  simp only [data,μ,one_div_one_div,sum]
  rw [show 1 + U.P.δ + (x - 1) = x + U.P.δ by ring]
  ring

theorem charge_at :
    U.P.charge = (U.data hh).p + (U.data hh).r +
      ((U.data hh).q - (U.data hh).p) / (1 - (U.data hh).ω) := by
  have hd := sub_pos.mpr (U.data hh).decrease
  have hp := (U.data hh).debt_pos (U.data hh).pp
  have he : U.P.charge = (U.data hh).p + (U.data hh).r + (U.data hh).debt (U.data hh).p *
      ((U.data hh).q - (U.data hh).p) /
        ((U.data hh).debt (U.data hh).p - (U.data hh).debt (U.data hh).q) := by
    change U.P.charge = (U.P.X - 1) + (1 - U.P.V) + (U.data hh).debt (U.P.X - 1) *
      (U.P.E - 1 - (U.P.X - 1)) / ((U.data hh).debt (U.P.X - 1) - (U.data hh).debt (U.P.E - 1))
    rw [U.debt_at hh,U.debt_at hh,sum,add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
    rfl
  rw [he,Data.ω,show 1 - (U.data hh).debt (U.data hh).q / (U.data hh).debt (U.data hh).p =
      ((U.data hh).debt (U.data hh).p - (U.data hh).debt (U.data hh).q) /
        (U.data hh).debt (U.data hh).p by
        rw [sub_div,div_self hp.ne']]
  field_simp

theorem full_cost :
    (U.data hh).G * ((U.data hh).z + (U.data hh).r) *
        ((U.data hh).p + (U.data hh).r +
      ((U.data hh).q - (U.data hh).p) / (1 - (U.data hh).ω)) <
      (U.data hh).Y * ((U.data hh).c + (U.data hh).r) * ((U.data hh).p + (U.data hh).r) := by
  have hb := sub_pos.mpr U.P.b1
  have hh' := sub_pos.mpr U.P.h1
  have he := U.βp
  rw [← U.charge_at hh,U.G_eq hh,Data.Y]
  simp only [data,U.shift_eq hh,k,sum]
  field_simp
  linarith only [U.fourth]

theorem odd_power :
    (1 + (U.data hh).μ * (U.data hh).p) ^ 4 * (U.data hh).q * (U.data hh).b * (U.data hh).h ^ 2 <
    ((U.data hh).q - (U.data hh).p) * ((U.data hh).p + (U.data hh).b) *
      ((U.data hh).p + (U.data hh).h) ^ 2 := by
  have h₁ := U.δp
  have h₂ := add_pos (one_pos.trans U.P.x1) U.P.dp
  have h := U.odd
  rw [Quartic,Twin.odd,Twin.odd,div_lt_div_iff₀ (pow_pos h₁ 4) (pow_pos h₂ 4)] at h
  simp only [data,μ,sum,sub_sub_sub_cancel_right]
  rw [show 1 + 1 / (1 + U.P.δ) * (U.P.X - 1) =
      (U.P.X + U.P.δ) / (1 + U.P.δ) by field_simp; ring]
  field_simp
  linarith only [h]

end Scene
end
end SPR.N9.Summit
