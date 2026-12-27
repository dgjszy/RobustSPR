import SPR.N8.Horizontal.MassRatio

/-!
# Two factor exchanges on the right window
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

namespace Scale

variable (F : Scale)

def lastRoot := F.L/F.G

theorem initialLast : 1 < F.lastRoot := (one_lt_div F.gp).mpr (F.gt.trans_lt F.ltL)

theorem lp : 0 < F.lastRoot := zero_lt_one.trans F.initialLast

def tilt := F.I/F.A*F.lastRoot

theorem tilted : 1 < F.tilt := one_lt_mul_of_lt_of_le ((one_lt_div F.AP).mpr F.ai) F.initialLast.le
theorem tiltp : 0 < F.tilt := zero_lt_one.trans F.tilted

theorem reach : F.s * F.tilt * F.R < F.J := by
  apply lt_of_mul_lt_mul_left _ F.gp.le
  apply lt_of_le_of_lt _ F.capacity
  have hp := mul_pos F.sp (mul_pos (div_pos F.IP F.AP) (mul_pos F.LP F.RP))
  rw [show F.G*(F.s*F.tilt*F.R) = F.s*(F.I/F.A)*(F.L*F.R) by
    have := F.gp
    have := F.AP
    unfold tilt lastRoot
    field_simp]
  unfold Frame.mass
  linarith only [mul_le_mul_of_nonneg_left ((one_le_div F.bp).mpr F.bp'.le) hp.le]

theorem short : F.s * F.tilt < F.J :=
  (lt_mul_of_one_lt_right (mul_pos F.sp F.tiltp) F.ltR).trans F.reach

theorem shift₁ {μ : ℝ} (hm : μ ≤ 1) :
    (1 - F.s * F.A * μ) * (1 - F.s * F.O) ≤ (1 - F.s * F.P) * (1 - F.s * F.O * μ) := by
  have ht := mul_nonneg (mul_nonneg F.sp.le (sub_nonneg.mpr (F.ai.trans F.io).le))
    (sub_nonneg.mpr hm)
  have he := (mul_lt_of_lt_one_right F.sp F.ot).trans F.st
  have hv := sub_nonneg.mpr ((mul_le_of_le_one_right (mul_pos F.sp F.OP).le hm).trans he.le)
  linarith only [ht,mul_nonneg (mul_nonneg F.sp.le (sub_nonneg.mpr F.pa.le)) hv]

theorem shift₂ (z : ℝ) (hz : 0 ≤ z) :
    (1 - F.A * z) * (1 - F.tilt * z) ≤ (1 - F.I * z) * (1 - F.lastRoot * z) := by
  have ht : F.A*F.tilt = F.I*F.lastRoot := by
    have := F.AP
    unfold tilt
    field_simp
  have h : F.I+F.lastRoot ≤ F.A+F.tilt := by
    apply le_of_mul_le_mul_left _ F.AP
    linarith only [ht,mul_pos (sub_pos.mpr F.ai) (sub_pos.mpr (F.At.trans F.initialLast))]
  linarith only [mul_le_mul_of_nonneg_right h hz,congrArg (fun x => x*z^2) ht]

theorem shift₃ {μ : ℝ} (hm : μ ≤ 1) :
    (1 - F.s * μ) * (1 - F.s * F.tilt * F.R) ≤ (1 - F.s * F.tilt * μ) * (1 - F.s * F.R) := by
  linarith only [mul_nonneg (mul_nonneg F.sp.le (sub_nonneg.mpr F.tilted.le))
    (sub_nonneg.mpr (hm.trans F.ltR.le))]

end Scale

end
end SPR.N8.Horizontal
