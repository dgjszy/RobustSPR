import SPR.N9.FreeNorm.Odd

/-!
# Bounds from both sides of the same rate and odd room
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem room_lt : V.κ < V.r₁*V.E * V.ch := by
  have h := (div_lt_iff₀ (add_pos one_pos V.src.roomCost_pos)).mp V.src.roomCost_bound
  rw [V.room_eq,V.ch_eq,κ,p₀,← sub_div,
    show V.src.k - V.src.K - V.src.oddGap = V.src.oddRoom by rfl,div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right h V.pos

theorem κ_share : V.m < V.r₁*(1 - V.D) * V.ch := by
  apply lt_of_mul_lt_mul_right _ V.Ep.le
  have hh := mul_lt_mul_of_pos_left V.room_lt (sub_pos.mpr V.Do)
  rw [V.κK,← V.mE] at hh
  linarith only [hh]

theorem gap_share : V.m < (V.r₁+V.ξ / V.E) * (1 - V.D) := by
  have hh : V.p₀ < V.ξ := by rw [V.odd_eq]; linarith only [V.ηp,V.ωp]
  have ht : V.κ < V.r₁*V.E + V.ξ := by linarith only [V.room_eq,hh]
  have he := mul_lt_mul_of_pos_left ht (sub_pos.mpr V.Do)
  rw [V.κK] at he
  apply lt_of_mul_lt_mul_right _ V.Ep.le
  rw [V.mE,mul_right_comm,add_mul,div_mul_cancel₀ _ V.Ep.ne',mul_comm _ (1 - V.D)]
  exact he

theorem S_min : 1 - V.D < V.S * (1 - V.D + V.m * (1 + V.H * V.coeff)) := by
  have h : V.r₁*(1 - V.D) < V.m := by
    apply lt_of_mul_lt_mul_right _ V.Ep.le
    rw [V.mE,mul_right_comm,V.room_eq,← V.κK,mul_comm]
    exact mul_lt_mul_of_pos_left (sub_lt_self _ V.pp) (sub_pos.mpr V.Do)
  have hc := V.src.roomMultiplier_gt
  rw [← V.multiplier_eq] at hc
  have he := mul_lt_mul_of_pos_right V.s_share (sub_pos.mpr V.Do)
  linarith only [he,mul_lt_mul_of_pos_left h (mul_pos V.sp (one_pos.trans hc))]

theorem mass_room : 1 + V.r₁ ≤ V.mass := V.src.lateScale_room
theorem mass_s : V.θ < V.S * V.mass := V.src.lateScale_s
theorem t_room : V.T * (1 + V.r₁) < 1 := V.src.roomShare_t

theorem length_eq : V.length = V.src.threeEarly / V.unit := by
  rw [length,← V.fifth,A,ξ,loc,loc,loc,← add_div,← add_div]
  rfl

theorem mass_mix :
    V.length + V.E * (1 + V.r₁) < (V.S * V.length + V.E) * V.mass := by
  rw [V.length_eq,E,div_mul_eq_mul_div,← add_div,← mul_div_assoc,← add_div,div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right V.src.lateScale_mix V.pos


end SPR.N9.FreeUnit.Chart
end
