import SPR.N9.FifthSpan.Paid

/-!
# Lower bounds using only early roots and two early measurements

For any lower estimate z of the fifth position above s, move the
increasing and decreasing parts to opposite ends of the interval.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

variable (D : Frame)

def leastFifth := D.ρ + D.π - D.τ + D.shortDistance

def earlyHead (w z : ℝ) := Real.sqrt 3 / 2 *
  ((D.fifthMax - D.r) / (D.fifthMax - D.c) * ((z - D.s) / (z - w)))

def earlySide (z : ℝ) := (z - D.s) / (z - D.η)

namespace Fifth
variable {D} (F : D.Fifth)

theorem lower_location {A : Width115.Axis} {o : ℝ} (hm : D.Matches A o)
    (he : D.EarlyRates) : D.leastFifth < F.v := by
  have hh := (hm.at_fifth F).1
  unfold surplusAt at hh
  unfold leastFifth
  linarith only [hh,D.short_lt he]

private theorem step {z w s v : ℝ} (hw : w < s) (hz : s < z) (hv : z < v) :
    (z - s) / (z - w) < (v - s) / (v - w) := by
  rw [div_lt_div_iff₀ (sub_pos.mpr (hw.trans hz)) (sub_pos.mpr (hw.trans (hz.trans hv)))]
  linarith only [mul_pos (sub_pos.mpr hw) (sub_pos.mpr hv)]

theorem first_slide {w z : ℝ} (hw : w < D.s) (hx : w < F.ξ) (hz : D.s < z)
    (hv : z < F.v) (hu : F.v < D.fifthMax) :
    0 < D.earlyHead w z ∧ D.earlyHead w z < F.headFloor := by
  have h₁ := sub_pos.mpr (F.cv.trans hu)
  have h₂ := sub_pos.mpr (D.rs'.trans (F.sv.trans hu))
  have h₃ := sub_pos.mpr hz
  have h₄ := sub_pos.mpr (hw.trans hz)
  have ht : 0 < Real.sqrt 3 / 2 := by positivity
  have hp := div_pos h₂ h₁
  have hq := div_pos h₃ h₄
  refine ⟨mul_pos ht (mul_pos hp hq),mul_lt_mul_of_pos_left ?_ ht⟩
  have hr := RentDrop.decrease (D.ra.trans (D.ab'.trans D.bc)) F.cv hu
  have hs := (step hw hz hv).trans (div_lt_div_of_pos_left (sub_pos.mpr F.sv)
    (sub_pos.mpr F.ξv) (sub_lt_sub_left hx F.v))
  rw [amp,← div_mul_div_comm]
  exact mul_lt_mul hr hs.le hq (hp.trans hr).le

theorem second_slide {z : ℝ} (hz : D.s < z) (hv : z < F.v) :
    0 < D.earlySide z ∧ D.earlySide z < F.sideFloor := by
  have he := D.ηb.trans (D.bc.trans D.cs)
  have hh : 1 < firstRatio (D := D) :=
    (one_lt_div (sub_pos.mpr (cb (D := D)))).mpr
      (sub_lt_sub_left (D.ra.trans (D.ab'.trans D.bc)) _)
  have hp := div_pos (sub_pos.mpr F.sv) (sub_pos.mpr F.ev)
  exact ⟨div_pos (sub_pos.mpr hz) (sub_pos.mpr (he.trans hz)),
    (step he hz hv).trans (lt_mul_of_one_lt_right hp hh)⟩

end Fifth
end
end SPR.N9.Twelve.Frame
