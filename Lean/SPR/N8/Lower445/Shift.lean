import SPR.N8.Lower445.Negative
import SPR.N8.Lower445.Chord
import SPR.N8.Projection445.Prices

/-!
# The effective displacement and the two early root ratios
-/

namespace SPR.N8.Lower445

noncomputable section

open Scale44 Shared44 General General.RadiusBound


namespace Reading

variable (B : Reading)

/-- Position of the first weak even root measured from the first contact. -/
def ρ := (B.P.r - B.P.τ) / B.R

theorem ρpos : 0 < B.ρ := div_pos (sub_pos.mpr B.P.head) B.rp

theorem ρeq : B.R * B.ρ = B.P.r - B.P.τ := mul_div_cancel₀ _ B.rp.ne'

theorem ρlt : B.ρ < B.profile.r := by
  apply lt_of_mul_lt_mul_left _ B.rp.le
  rw [B.ρeq]
  change _ < B.R * (B.G.s - 1)
  rw [mul_sub, B.s, mul_one, Units.R]
  linarith only [B.P.tp]

theorem root : B.R * B.profile.r = B.P.r := by
  change B.R * (B.G.s - 1) = _
  rw [mul_sub, B.s, mul_one, Units.R]
  ring

theorem origin_shift {c : ℝ} (H : Origin B c) :
    (c - 1) * B.profile.r < c * B.ρ := by
  apply lt_of_mul_lt_mul_left _ B.rp.le
  rw [mul_left_comm, B.root, mul_left_comm, B.ρeq]
  linarith only [H.small]

theorem delta : B.G.Δ * (1 + B.ρ) = 1 := by
  apply mul_left_cancel₀ B.rp.ne'
  have he : B.R * (1 + B.ρ) = B.P.s - B.P.τ := by
    rw [mul_add, mul_one, B.ρeq, Units.R]
    ring
  rw [mul_left_comm, he, B.δ, mul_one]

theorem factors {t v e y : ℝ} (h : B.R * t = B.P.s - v)
    (he : e * (y - B.P.s) = B.R) (hp : 0 < e) :
    (y - v) / (y - B.P.r) = (1 + t * e) / (1 + e) := by
  refine B.unit_ratio hp.ne' (B.far h he) ?_
  simpa only [one_mul] using B.far (show B.R * 1 = B.P.s - B.P.r by rw [mul_one]; rfl) he

theorem after {t v : ℝ} (h : B.R * t = B.P.s - v) :
    B.R * (B.ρ + (1 - t)) = v - B.P.τ := by
  rw [mul_add, B.ρeq, mul_sub, mul_one, h, Units.R]
  ring

/-- The two factors retained in the double comparison. -/
def shrink (t : ℝ) := (t + (1 - t) * B.G.t) * (t + (1 - t) * B.G.J)

theorem blend (t : ℝ) {d : ℝ} (h : 0 < d) :
    (1 + t * d) / (1 + d) = t + (1 - t) * (1 / (1 + d)) := by
  field_simp
  ring

variable {B} {c : ℝ} (H : Origin B c)
include H

theorem cut {t v : ℝ} (h : B.R * t = B.P.s - v)
    (ha : B.P.ρ < v) (hw : v ≤ B.P.w) :
    2 * B.ρ < (B.ρ + (1 - t)) * B.shrink t := by
  have hc := attenuation B.P.toPositions B.P.head (B.P.ra.trans (B.P.ar.trans ha))
    (hw.trans_lt (B.P.wf.trans B.P.fi)) (double H ha hw)
  rw [B.factors h B.d B.G.dp, B.factors h B.y B.G.yp,
    blend t B.G.dp, blend t B.G.yp] at hc
  apply lt_of_mul_lt_mul_left _ B.rp.le
  rw [mul_left_comm, B.ρeq, ← mul_assoc, B.after h, shrink, ← mul_assoc]
  exact hc

theorem cut_i : 2 * B.ρ < (B.ρ + (1 - B.G.i)) * B.shrink B.G.i :=
  cut H B.i B.P.re B.P.ew.le

theorem cut_w : 2 * B.ρ < (B.ρ + (1 - B.G.w)) * B.shrink B.G.w :=
  cut H B.w B.P.rwρ le_rfl

end Reading

end
end SPR.N8.Lower445
