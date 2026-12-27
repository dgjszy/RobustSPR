import SPR.N9.TailQuad.Carrier

/-!
# Eliminate the kernel at a marked weak minimum
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

/-- Value and derivative of one real price divided by the common carrier. -/
def gainAt (B : ℝ[X]) (t : ℝ) := B.eval t / M.carrier.eval t
def speedAt (B : ℝ[X]) (t : ℝ) :=
  (B.derivative.eval t - M.carrier.derivative.eval t * M.gainAt B t) / M.carrier.eval t

/-- A marked reading can have multiplicity greater than two. -/
structure Track (B : ℝ[X]) (t : ℝ) : Prop where
  before : t < M.seven.t
  cost : 0 < M.carrier.eval t
  value : B.eval t = M.upperSheet.eval t
  slope : B.derivative.eval t = M.upperSheet.derivative.eval t

theorem mark {u v : Bool} {B : ℝ[X]} {t : ℝ} (he : M.upperSheet - B = M.D.Q u v)
    (ht : 0 < t) (hp : t < M.seven.t) (ha : t ≠ M.low.t) (hb : t ≠ M.high.t)
    (hy : t ≠ M.six.t) (hz : (M.D.Q u v).eval t = 0) : M.Track B t := by
  have hm : IsLocalMin (fun x => (M.D.Q u v).eval x) t := by
    filter_upwards [lt_mem_nhds ht] with x hx
    rw [hz]
    exact (M.ok.sheet u v).nonneg _ hx.le
  have hd := hm.hasDerivAt_eq_zero ((M.D.Q u v).hasDerivAt t)
  rw [← he,map_sub,eval_sub] at hd
  rw [← he,eval_sub] at hz
  exact ⟨hp,M.carrier_pos hp ha hb hy,(sub_eq_zero.mp hz).symm,(sub_eq_zero.mp hd).symm⟩

namespace Track
variable {M} {B L : ℝ[X]} {t : ℝ} (H : M.Track B t) (h : M.Tail L)
include H h

theorem read : M.gainAt B t = h.kernel.value t := by
  rw [gainAt,H.value,h.form H.before,mul_div_cancel_left₀ _ H.cost.ne']

theorem derivative : M.speedAt B t = h.kernel.slope t := by
  rw [speedAt,H.slope,h.form_rate H.before,H.read h,add_sub_cancel_left,
    mul_div_cancel_left₀ _ H.cost.ne']

end Track

end
end SPR.N9.FreePin.Layout
