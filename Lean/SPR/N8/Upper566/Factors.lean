import SPR.N8.Upper566.Restore

/-!
# All upper spectra keep the same eighth power of the distance unit
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

namespace Reading.Valid

variable {R : Reading} (V : R.Valid)

include V

theorem X_eq (t : ℝ) : R.X (R.back t) = R.unit^4 * V.scene.X t := by
  rw [Frame.X, Lower44.quartic, R.diff, R.diff, R.diff, R.diff]
  change _ = R.unit^4 * ((R.at' R.r-t)*(R.at' R.s-t)*(R.at' R.h-t)*(R.at' R.l-t))
  ring

theorem hi_eq (t : ℝ) : R.hi (R.back t) = R.unit^4 * V.scene.F t := by
  rw [Frame.hi, Lower44.quartic, R.diff, R.diff, R.diff, R.diff]
  change _ = R.unit^4 * ((R.at' R.ρ-t)*(R.at' R.f-t)*(R.at' R.γ-t)*(R.at' R.δ-t))
  ring

theorem low_odd (t : ℝ) :
    R.g * R.lowerOdd (R.back t) = R.unit^4 * V.scene.h₀ t := by
  rw [Frame.lowerOdd, Lower44.cubic, R.diff, R.diff, R.diff]
  change _ = R.unit^4 * (R.g/R.unit * ((R.at' R.η-t)*(R.at' R.β-t)*(R.at' R.N-t)))
  have hu := R.unit_pos
  field_simp

theorem high_odd (t : ℝ) :
    R.G * R.upperOdd (R.back t) = R.unit^4 * V.scene.H t := by
  rw [Frame.upperOdd, Lower44.cubic, R.diff, R.diff, R.diff]
  change _ = R.unit^4 * (R.G/R.unit * ((R.at' R.ξ-t)*(R.at' R.A-t)*(R.at' R.B-t)))
  have hu := R.unit_pos
  field_simp

theorem P_eq (t : ℝ) :
    R.P R.L (R.back t) = R.unit^8 * V.scene.P t := by
  rw [Frame.P, R.step, R.step, R.step]
  change _ = R.unit^8 * (((t-R.at' R.a)*(t-R.at' R.b)*(t-R.at' R.z))^2 *
    (R.L.val (R.back t)/R.unit^2))
  have hu := R.unit_pos
  field_simp

theorem gap_eq (t : ℝ) : R.gap (R.back t) = R.unit^4 * V.scene.gap t := by
  rw [← V.odd, V.low_odd, V.high_odd, Corridor566.Scene.gap, mul_sub]

theorem even_eq (t : ℝ) : R.width (R.back t) = R.unit^4 * V.scene.E t := by
  rw [← V.even, V.hi_eq, V.lo_eq, Corridor566.Scene.E, mul_sub]

end Reading.Valid

end
end SPR.N8.Upper566
