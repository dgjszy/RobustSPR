import SPR.N9.Angle115.Physical

/-!
# A norm bound retaining the actual first radius
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

def rad (t : ℝ) := Real.sqrt (D.L.val t)

namespace Live
variable {D} (h : D.Live)
include h

theorem rad_sq (t : ℝ) : (D.rad t)^2 = D.L.val t := Real.sq_sqrt (h.global _)

theorem contract {t u : ℝ} (he : t ≤ u) : D.rad t ≤ D.rad u + (u-t) := by
  have hs : D.L.m-u ≤ D.rad u := by
    have hm := h.square u
    nlinarith only [hm,h.rad_sq u,
      show 0 ≤ D.rad u from Real.sqrt_nonneg _]
  have hv : D.L.val t = D.L.val u + 2*(u-t)*(D.L.m-u)+(u-t)^2 := by
    unfold Twin.Pair.val Twin.quad
    ring
  apply le_of_sq_le_sq _ (add_nonneg (show 0 ≤ D.rad u from Real.sqrt_nonneg _) (sub_nonneg.mpr he))
  rw [h.rad_sq,hv]
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr he),h.rad_sq u]

/-- Any lower estimate on the starting radius can be inserted before squaring. -/
theorem lower_ratio {v : ℝ} (hv : D.s-D.τ < v) (hw : v ≤ D.rad D.τ) :
    (v-(D.s-D.τ))^2*D.L.val D.r ≤ (v-(D.r-D.τ))^2*D.L.val D.s := by
  have hr := D.ra.trans (D.ab'.trans (D.bc.trans D.cs))
  have hm := (h.contract D.τr.le)
  have hn := h.contract hr.le
  have hu : (v-(D.s-D.τ))*D.rad D.r ≤ (v-(D.r-D.τ))*D.rad D.s := by
    have he : v-(D.r-D.τ) ≤ D.rad D.r := by linarith only [hm,hw]
    linarith only [mul_le_mul_of_nonneg_left hn
      (sub_nonneg.mpr ((sub_lt_sub_right hr D.τ).trans hv).le),
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hr.le)]
  have hl := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hv.le)
    (show 0 ≤ D.rad D.r from Real.sqrt_nonneg _)) hu 2
  rwa [mul_pow,mul_pow,h.rad_sq,h.rad_sq] at hl
end Live

end
end SPR.N9.Twelve.Frame
