import SPR.N9.FifthSlope.Station

/-!
# Eliminate all three early odd roots from the fifth charge
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
variable {D : Frame} (F : D.Fifth)

/-- The estimate is affine in a chosen lower bound for the observed rate. -/
def costAt (z : ℝ) :=
  F.directHead * ((D.i - D.τ) + (F.v - D.τ) * (F.v - D.i) * z)

theorem positive_shift (b : F.Budget) :
    1 / (F.v - D.i) < F.denom / F.numer := by
  have hi := sub_pos.mpr (F.iu.trans F.uv)
  have h := mul_lt_mul (F.early_pair b) (sub_lt_sub_left F.iu F.v).le
    (sub_pos.mpr F.uv) F.denom_pos.le
  rw [div_lt_div_iff₀ hi F.numer_pos, one_mul]
  exact h

theorem charge_factor :
    F.fifthCost = F.directHead * ((F.v - D.i) * (F.oddDistance * (F.denom / F.numer))) *
      ((F.v - D.α) / F.v) := by
  have hv := F.vp
  have he := sub_pos.mpr F.ev
  have hh (x : ℝ) : x = x * (F.v * F.v⁻¹) * ((F.v - D.η)⁻¹ * (F.v - D.η)) := by
    rw [mul_inv_cancel₀ hv.ne', inv_mul_cancel₀ he.ne', mul_one, mul_one]
  rw [hh F.fifthCost]
  unfold fifthCost head directHead oddDistance denom numer
  simp only [div_eq_mul_inv, mul_inv_rev]
  simp only [mul_left_comm, mul_comm, mul_assoc]

theorem derivative_cost (b : F.Budget) (m : F.Minimum)
    {z : ℝ} (hz : z ≤ max 0 (F.debit + F.rateExtra)) :
    F.costAt z * ((D.τ - D.α) / D.τ) < F.fifthCost := by
  have hs : 1 / (F.v - D.i) + z < F.denom / F.numer := by
    refine (add_le_add_right hz _).trans_lt ?_
    rw [add_max, add_zero,← add_assoc, F.station m]
    exact max_lt (F.positive_shift b) (F.slope_bound b)
  have ha := sub_pos.mpr F.tv
  have hi := sub_pos.mpr (F.iu.trans F.uv)
  have hu := F.divider b
  have hd := mul_lt_mul_of_pos_left hs ha
  have hx : (D.i - D.τ) + (F.v - D.τ) * (F.v - D.i) * z <
      (F.v - D.i) * (F.oddDistance * (F.denom / F.numer)) := by
    have h₀ := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr
      (show (F.v - D.τ) * (1 / (F.v - D.i) + z) <
        F.oddDistance * (F.denom / F.numer) + 1 from hd.trans (sub_lt_iff_lt_add.mp hu))) hi
    have h₁ : (F.v - D.i) * (1 / (F.v - D.i)) = 1 := by rw [mul_one_div, div_self hi.ne']
    linarith only [h₀, congrArg (fun x : ℝ => (F.v - D.τ) * x) h₁]
  rw [F.charge_factor]
  exact mul_lt_mul (mul_lt_mul_of_pos_left hx F.direct_pos) F.start_step.le
    (div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ))
    (mul_pos F.direct_pos (mul_pos hi (mul_pos (F.distance_pos b)
      (div_pos F.denom_pos F.numer_pos)))).le

end
end SPR.N9.Twelve.Frame.Fifth
