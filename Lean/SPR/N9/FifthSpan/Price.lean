import SPR.N9.Trim115.Early
import SPR.N9.SlopeDrop.Cut

/-!
# A two-term cost at the third weak even root

The same initial amplitude is removed from both costs. The two resulting
lower bounds do not use the positions of the fourth true roots.
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

variable {D : Frame} (F : D.Fifth)

def headFloor := Real.sqrt 3 / 2 * F.amp

def sideFloor := F.eta * firstRatio (D := D)

def originUnit := (D.τ - D.α) / D.τ * (D.i - D.τ)

theorem headFloor_pos : 0 < F.headFloor := mul_pos (by positivity) F.amp_pos

theorem sideFloor_pos : 0 < F.sideFloor := mul_pos
  (div_pos (sub_pos.mpr F.sv) (sub_pos.mpr F.ev))
  (div_pos (sub_pos.mpr (D.rs'.trans D.sβ')) (sub_pos.mpr (cb (D := D))))

theorem originUnit_pos : 0 < originUnit (D := D) := mul_pos
  (div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ)) (sub_pos.mpr D.τi)

theorem lower_head (b : F.Budget) :
    F.headFloor * originUnit (D := D) < F.fifthCost := by
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr F.vh).le
  have ht := sub_pos.mpr D.τh
  refine lt_of_eq_of_lt ?_ ((F.plain_low b).trans_eq ?_)
  · unfold headFloor originUnit clip
    field_simp
  unfold plain fifthCost
  ring

theorem lower_side :
    F.sideFloor * originUnit (D := D) < F.sixthCost := by
  have hp := div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ)
  have hv := F.iu.trans F.uv
  have hc : 1 < (D.β - D.i) / (D.β - F.v) :=
    (one_lt_div (sub_pos.mpr F.vb)).mpr (sub_lt_sub_left hv _)
  have hs := mul_lt_mul F.start_step (sub_lt_sub_right hv D.τ).le
    (sub_pos.mpr D.τi) (hp.trans F.start_step).le
  apply (mul_lt_mul_of_pos_left hs F.sideFloor_pos).trans
  rw [sixthCost, show (F.v - D.τ) * F.base =
    F.sideFloor * ((F.v - D.α) / F.v * (F.v - D.τ)) by unfold sideFloor base alpha; ring]
  exact lt_mul_of_one_lt_right
    (mul_pos F.sideFloor_pos (mul_pos (hp.trans F.start_step) (sub_pos.mpr F.tv))) hc

/-- The common height is retained for the two different positive charges. -/
theorem height_price (h : D.Live) (b : F.Budget) :
    F.headFloor * (D.h - F.v) + F.sideFloor * (D.h - D.β) <
      D.mass * (D.h - D.τ) := by
  apply lt_of_mul_lt_mul_right _ (originUnit_pos (D := D)).le
  have ht := add_lt_add (mul_lt_mul_of_pos_right (F.lower_head b) (sub_pos.mpr F.vh))
    (mul_lt_mul_of_pos_right F.lower_side (sub_pos.mpr D.βh))
  refine lt_of_eq_of_lt ?_ ((ht.trans (F.at_h h b)).trans_eq ?_)
  · ring
  unfold originUnit initial
  ring

end
end SPR.N9.Twelve.Frame.Fifth
