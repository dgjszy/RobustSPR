import SPR.N9.SevenRate.Factor

/-!
# The two lower interpolation points, with no split at equality
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Bow
variable (M : Face)

abbrev low := min M.c M.ξ
abbrev high := max M.c M.ξ

theorem alow : M.a < M.low := lt_min (M.au.trans M.uc) M.aξ
theorem highv : M.high < M.v := (max_lt M.cs M.ξs).trans M.sv
theorem lowhigh : M.low ≤ M.high := min_le_max
theorem lowv : M.low < M.v := M.lowhigh.trans_lt M.highv

theorem sort (t : ℝ) : (M.c-t)*(M.ξ-t) = (t-M.low)*(t-M.high) := by
  unfold low high
  rcases le_total M.c M.ξ with h|h
  · rw [min_eq_left h,max_eq_right h]
    ring
  rw [min_eq_right h,max_eq_left h]
  ring

theorem early_linear : ∃ e, ∀ t, M.early t = M.early M.low + e*(t-M.low) := by
  refine ⟨M.κ*(M.r+M.s-M.c-M.ξ),fun t ↦ ?_⟩
  unfold early
  ring

variable {M} {R : ℝ[X]} (H : M.Residual R)
include H

theorem difference {t : ℝ} (ht : t < M.v) :
    (M.v-t)*M.ratio t*weighted R M.q M.l t - M.early t =
      (t-M.low)*(t-M.high)*((M.late t-M.κ*M.base t)/M.base t) := by
  rw [form H ht,div_sub' (M.base_pos ht).ne',mul_comm (M.base t) (M.early t),
    M.line_eq,M.sort,mul_div_assoc]

/-- The first divided contact can be at the origin. The two interpolation
roots may coincide. -/
theorem initial_rate : 0 < sec R M.q M.l M.a M.low := by
  have he := difference H M.lowv
  rw [sub_self,zero_mul,zero_mul,sub_eq_zero] at he
  apply rising H.bound.degree (H.top.symm ▸ M.sp) H.bound.nonneg M.init M.alow M.lowhigh
    M.highv M.vl M.lq _ he M.early_linear _ (M.falling M.lowv)
  · rw [form H M.av,div_lt_iff₀ (M.base_pos M.av)]
    exact M.strict_error
  refine ⟨fun t ↦ (M.late t-M.κ*M.base t)/M.base t,?_,fun _ _ ht ↦ difference H ht⟩
  apply ContinuousAt.div _ _ (M.base_pos M.highv).ne'
  · unfold late price base
    fun_prop
  unfold base
  fun_prop

end
end SPR.N9.LastSeven.Face
