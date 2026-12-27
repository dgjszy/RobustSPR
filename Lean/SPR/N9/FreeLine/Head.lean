import SPR.N9.FreeLine.Premium

/-!
# One cost using the same last root in the first and middle estimates
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

def heightRatio := V.E / (V.E + V.L)
def multiplier := V.src.latePremium V.src.l

theorem Lp : 0 < V.L := one_pos.trans V.lo

theorem J_inv : V.J * V.src.jFraction = 1 := by
  have := sub_pos.mpr V.src.vj
  have := sub_pos.mpr V.src.vq
  unfold J jFraction
  field_simp

theorem height_eq : V.heightRatio = V.src.fifthHeight := by
  rw [heightRatio,div_eq_iff (add_pos V.Ep V.Lp).ne',E,L]
  have := V.pos
  field_simp
  rw [mul_comm V.unit]
  exact V.src.tilt_height.symm

theorem multiplier_gt : V.extra < V.multiplier := V.src.fee_l
theorem extra_gt : 1 < V.extra := V.src.lFee_gt

theorem headMultiplier_eq :
    V.multiplier * (V.Q + V.r) = V.Q + 1 / V.J := by
  have hh : 1 / V.J = V.src.jFraction :=
    (div_eq_iff V.Jp.ne').mpr ((V.J_inv.symm).trans (mul_comm _ _))
  rw [hh,Q,multiplier,r]
  have := V.pos
  field_simp
  unfold unit
  linarith only [V.src.fraction_premium]

theorem cost_eq : V.cost = V.α * V.heightRatio * V.multiplier := by
  rw [V.height_eq]
  unfold cost headTerm multiplier α
  ring

theorem cost_extra : V.α * V.heightRatio * V.extra < V.cost := by
  rw [V.cost_eq]
  exact mul_lt_mul_of_pos_left V.multiplier_gt
    (mul_pos V.αp (div_pos V.Ep (add_pos V.Ep V.Lp)))

theorem cost_last :
    V.cost * (V.Q + V.r) = V.α * V.heightRatio * (V.Q + 1 / V.J) := by
  rw [V.cost_eq,mul_assoc _ V.multiplier,V.headMultiplier_eq]

theorem cost_exact :
    V.cost * (V.Q + V.r) = V.α * V.Q * ((V.E + V.T / V.J) / (V.E + V.L)) := by
  rw [V.cost_last,heightRatio]
  have := V.Jp
  have := add_pos V.Ep V.Lp
  field_simp
  linarith only [congrArg (fun t => V.α * t) V.TQ]

theorem height_lower : V.K / (1 + V.K) < V.heightRatio := by
  rw [heightRatio,div_lt_div_iff₀ (add_pos one_pos V.Kp) (add_pos V.Ep V.Lp)]
  linarith only [mul_lt_mul_of_pos_right V.mL V.Ep,
    congrArg (fun t => t * V.L) V.mE]


end SPR.N9.FreeUnit.Chart
end
