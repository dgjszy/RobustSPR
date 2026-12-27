import SPR.N9.LastCost.Pay

/-!
# Two-pole interpolation of the cubic without choosing a negative root
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

private theorem identity {J : ℝ[X]} (h : Sheet J 3) (a g y m : ℝ) :
    (m-y)*(J.eval g*((y-a)*(m-a))-J.eval a*((y-g)*(m-g))) =
      (g-a)*(J.coeff 3*((m-y)*(y-a)*(m-a)*(y-g)*(m-g)) +
       (J.eval y*((m-a)*(m-g))-J.eval m*((y-a)*(y-g)))) := by
  rw [h.cubic g,h.cubic a,h.cubic y,h.cubic m]
  ring

variable {M} {J : ℝ[X]} (h : Peel M.upper J M.b M.u M.w)
include h

/-- A common secant for every early-late pair straddling s. -/
theorem increase {t : ℝ} (hs : M.s ≤ t) (ht : t < M.y) :
    J.eval M.a*((M.y-t)*(M.m-t)) < J.eval t*((M.y-M.a)*(M.m-M.a)) := by
  have hy := h.pos M.yP
  have ht' := ht.trans M.ym
  have h₀ := M.ar.trans M.rs
  have hg := h₀.trans_le hs
  have hr : J.eval M.m*(M.y-t) < J.eval M.y*(M.m-t) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (M.sv.trans M.vy)).le
    linarith only [mul_nonneg (mul_pos hy (sub_pos.mpr M.ym)).le
      (sub_nonneg.mpr hs),mul_lt_mul_of_pos_left (weight h) (sub_pos.mpr ht)]
  have hp : 0 < J.eval M.y*((M.m-M.a)*(M.m-t))-J.eval M.m*((M.y-M.a)*(M.y-t)) := by
    apply sub_pos.mpr
    rw [mul_left_comm, mul_left_comm (J.eval M.y)]
    exact mul_lt_mul_of_pos (sub_lt_sub_right M.ym _) hr
      (sub_pos.mpr M.ay) (mul_pos hy (sub_pos.mpr ht'))
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (sub_pos.mpr M.ym).le
  rw [identity h.sheet]
  have he := mul_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr M.ym)
    (sub_pos.mpr M.ay)) (sub_pos.mpr M.am)) (sub_pos.mpr ht)) (sub_pos.mpr ht')
  exact mul_pos (sub_pos.mpr hg) (add_pos_of_nonneg_of_pos
    (mul_nonneg h.sheet.outer.2 he.le) hp)

end
end SPR.N9.LastSeven.Face
