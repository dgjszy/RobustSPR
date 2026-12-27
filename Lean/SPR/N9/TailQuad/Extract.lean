import SPR.N9.TailQuad.Rising

/-!
# Two-pole form with the actual three amplitude readings
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

namespace Tail
variable {M} {L : ℝ[X]} (h : M.Tail L)

def kernel (_h : M.Tail L) : Kernel where
  s := M.D.w 4
  p := M.seven.t
  q := M.sevenH.t
  A := L.eval M.seven.t / (M.sevenH.t-M.seven.t)
  B := L.eval M.sevenH.t / (M.sevenH.t-M.seven.t)
  k := L.coeff 2
  sp := M.sp₀
  pq := M.order_pq
  a := div_pos _h.posP (sub_pos.mpr M.order_pq)
  b := div_pos _h.posQ (sub_pos.mpr M.order_pq)
  top := _h.positive
  gap := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right _h.cap (sub_pos.mpr M.order_pq)

include h

theorem normalized {t : ℝ} (hp : t < M.seven.t) :
    (M.seven.t-t)*(M.sevenH.t-t)*h.kernel.value t = L.eval t := by
  have he := h.kernel.expansion hp
  refine he.trans ?_
  change L.coeff 2 * ((M.seven.t-t)*(M.sevenH.t-t)) +
    L.eval M.seven.t / (M.sevenH.t-M.seven.t)*(M.sevenH.t-t) -
    L.eval M.sevenH.t / (M.sevenH.t-M.seven.t)*(M.seven.t-t) = _
  have hd := sub_pos.mpr M.order_pq
  simp only [eval_eq_sum_range' (show L.natDegree < 3 from Nat.lt_succ_of_le h.bound.degree),
    Finset.sum_range_succ,Finset.sum_range_zero]
  field_simp
  ring

theorem reconstruction (t : ℝ) :
    M.upperSheet.eval t = ((t-M.low.t)*(t-M.high.t)*(t-M.six.t))^2 * L.eval t := by
  rw [h.stripped.factor,eval_mul,eval_pow,eval_nodeProduct,Fin.prod_univ_three]
  rfl

theorem lower (t : ℝ) (hs : M.D.w 4 ≤ t) (hp : t < M.seven.t) :
    M.hi*M.lead true true*((M.seven.t-t)*(M.sevenH.t-t)) < L.eval t := by
  have he := h.kernel.floor hs hp
  rw [← h.normalized hp,← h.top,mul_comm (L.coeff 2)]
  exact mul_lt_mul_of_pos_left he
    (mul_pos (sub_pos.mpr hp) (sub_pos.mpr (hp.trans M.order_pq)))

end Tail

end
end SPR.N9.FreePin.Layout
