import SPR.N9.SixthSlope.Quadratic

/-!
# A uniform strict slope bound between the early node and the upper weak root
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

open Bow

theorem lowg : M.low < M.g := M.lowv.trans M.vg
theorem cg : M.c < M.g := M.cs.trans M.sg
theorem qz : M.q < M.z := M.qn.trans M.nz

variable {M} {R : ℝ[X]} (h : M.Residual R)
include h

theorem quadratic_pos {t : ℝ} (hx : M.low < t) (ht : t < M.l) : 0 < R.eval t := by
  have hh := initial_rate h
  have hl := M.init.trans_lt (M.alow.trans (hx.trans ht))
  have hk := chord_lt (R := R) (h.top.symm ▸ M.sp) (h.bound.nonneg M.l hl.le)
    M.lq hx.le M.alow ht
  have he := mul_pos (sub_pos.mpr hx) (hh.trans hk)
  rw [← chord h.bound.degree (hx.trans ht) ht,sub_pos] at he
  have hn := div_nonneg (mul_nonneg (sub_pos.mpr ((hx.trans ht).trans M.lq)).le
    (h.bound.nonneg M.low (M.init.trans M.alow.le))) (sub_pos.mpr (hx.trans ht)).le
  have hp : 0 < weighted R M.q M.l t := hn.trans_lt he
  rw [weighted,lt_div_iff₀ (sub_pos.mpr ht),zero_mul] at hp
  exact pos_of_mul_pos_right hp (sub_pos.mpr (ht.trans M.lq)).le

theorem slope_lt {t : ℝ} (hx : M.low < t) (ht : t < M.l) :
    R.derivative.eval t / R.eval t < 1/(t-M.a)+1/(t-M.low) := by
  have ha := sub_pos.mpr (M.alow.trans hx)
  have hb := sub_pos.mpr hx
  have hl := sub_pos.mpr (M.alow.trans (hx.trans ht))
  rw [div_lt_iff₀ (quadratic_pos h hx ht),quad_deriv h,quad_eval h t]
  have hk := mul_pos (quad_positive h) (sq_pos_of_pos ha)
  have hc := mul_nonneg (h.bound.nonneg M.a M.init)
    (add_pos (mul_pos hl hb) (mul_pos ha (sub_pos.mpr ht))).le
  field_simp
  apply lt_of_mul_lt_mul_left _ hl.le
  linarith only [hk,hc]

end
end SPR.N9.LastSeven.Face
