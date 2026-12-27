import SPR.N8.Constant33.Interval

/-!
# Eliminating the residue and then its pole distance
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem narrow (h : R.Level) :
    R.residue * (R.P + R.E) < R.V * ((R.E - R.g) * (R.P + R.g)) :=
  (div_lt_iff₀ (mul_pos (sub_pos.mpr H.gE) (add_pos H.Pp H.gp))).mp (H.upper_bound h)

theorem slope_p (h : R.Level) :
    R.Ξ * (R.z - R.g) * (R.P + R.E) < R.V * (R.P + R.g) := by
  have h₀ := mul_lt_mul_of_pos_right (H.slope_bound h) (add_pos H.Pp H.Ep)
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr H.gE).le
  linarith only [h₀, H.narrow h]

theorem cost_p (h : R.Level) :
    R.D * R.I * R.g * (R.P + R.E) < R.V * (R.E - R.g) * R.P := by
  have h₀ := (lt_div_iff₀ (mul_pos (add_pos H.Pp H.gp) H.gp)).mp (H.lower_bound h)
  apply lt_of_mul_lt_mul_left _ (add_pos H.Pp H.gp).le
  linarith only [mul_lt_mul_of_pos_right h₀ (add_pos H.Pp H.Ep),
    mul_lt_mul_of_pos_right (H.narrow h) H.Pp]

theorem slope_D (h : R.Level) :
    R.Ξ * R.z * (R.D + R.E) - R.V * R.D < (R.Ξ * (R.D + R.E) + R.V) * R.g := by
  have h₁ := mul_lt_mul_of_pos_right (H.slope_p h) (add_pos H.Dp H.Ep)
  have h₂ := mul_pos H.Vpos (mul_pos (sub_pos.mpr H.PD) (sub_pos.mpr H.gE))
  apply lt_of_mul_lt_mul_left _ (add_pos H.Pp H.Ep).le
  linarith only [h₁, h₂]

theorem cost_D (h : R.Level) :
    R.g * (R.V + (R.D + R.E) * R.I) < R.V * R.E := by
  have h₁ := mul_lt_mul_of_pos_right (H.cost_p h) (add_pos H.Dp H.Ep)
  have h₂ := mul_pos (mul_pos H.Vpos (sub_pos.mpr H.gE))
    (mul_pos (sub_pos.mpr H.PD) H.Ep)
  apply lt_of_mul_lt_mul_left _ (mul_pos H.Dp (add_pos H.Pp H.Ep)).le
  linarith only [h₁, h₂]

theorem flat_necessary (h : R.Level) :
    R.I * (R.Ξ * R.z * (R.C + R.m) - R.V * R.D) - R.V ^ 2 - R.V * R.Ξ * R.m < 0 := by
  have he := add_pos H.Dp H.Ep
  have h₁ := mul_lt_mul_of_pos_right (H.slope_D h) (add_pos H.Vpos (mul_pos he H.Ipos))
  have h₂ := mul_lt_mul_of_pos_left (H.cost_D h) (add_pos (mul_pos H.Ξpos he) H.Vpos)
  rw [show R.C + R.m = R.D + R.E by unfold Frame.C Frame.m Frame.D Frame.E; ring]
  apply lt_of_mul_lt_mul_left _ he.le
  rw [← R.E_eq] at *
  linarith only [h₁, h₂]

end Valid

end
end SPR.N8.Tail33
