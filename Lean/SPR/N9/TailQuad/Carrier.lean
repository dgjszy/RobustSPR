import SPR.N9.TailQuad.Extract

/-!
# Take all four contact derivatives against one denominator
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

open Filter Set Topology

def carrier :=
  ((X-C M.low.t)*(X-C M.high.t)*(X-C M.six.t))^2 *
    ((C M.seven.t-X)*(C M.sevenH.t-X))

theorem carrier_eval (t : ℝ) :
    M.carrier.eval t = ((t-M.low.t)*(t-M.high.t)*(t-M.six.t))^2 *
    ((M.seven.t-t)*(M.sevenH.t-t)) := by
  simp only [carrier,eval_mul,eval_pow,eval_sub,eval_X,eval_C]

theorem carrier_pos {t : ℝ} (ht : t < M.seven.t) (ha : t ≠ M.low.t)
    (hb : t ≠ M.high.t) (hy : t ≠ M.six.t) : 0 < M.carrier.eval t := by
  rw [M.carrier_eval]
  exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ha)
    (sub_ne_zero.mpr hb)) (sub_ne_zero.mpr hy)))
    (mul_pos (sub_pos.mpr ht) (sub_pos.mpr (ht.trans M.order_pq)))

def frontBill := M.D.P true * M.D.W true
def jointBill := M.frontBill + M.D.P false * M.D.W false

theorem remove_front : M.upperSheet - M.frontBill = M.D.Q true false := by
  unfold upperSheet frontBill Data.Q Data.W
  ring

theorem remove_joint : M.upperSheet - M.jointBill = M.D.Q false false := by
  unfold upperSheet jointBill frontBill Data.Q Data.W
  ring

namespace Tail
variable {M} {L : ℝ[X]} (h : M.Tail L)
include h

theorem form {t : ℝ} (hp : t < M.seven.t) :
    M.upperSheet.eval t = M.carrier.eval t * h.kernel.value t := by
  rw [h.reconstruction,M.carrier_eval,mul_assoc _ _ (h.kernel.value t),h.normalized hp]

theorem form_rate {t : ℝ} (hp : t < M.seven.t) :
    M.upperSheet.derivative.eval t =
    M.carrier.derivative.eval t * h.kernel.value t + M.carrier.eval t * h.kernel.slope t := by
  have hf : (fun x => M.upperSheet.eval x) =ᶠ[𝓝 t]
      (fun x => M.carrier.eval x * h.kernel.value x) := by
    filter_upwards [gt_mem_nhds hp] with x hx
    exact h.form hx
  exact (M.upperSheet.hasDerivAt t).unique
    (((M.carrier.hasDerivAt t).mul (h.kernel.derive hp)).congr_of_eventuallyEq hf)

end Tail

end
end SPR.N9.FreePin.Layout
