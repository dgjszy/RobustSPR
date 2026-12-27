import SPR.N9.TailQuad.Charge

/-!
# Removing logarithms at the two positive tail readings
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.General.RadiusBound
open Terminal.Frame
variable (M : Layout)

theorem sp₀ : M.D.w 4 < M.seven.t := M.seven.left 4 (by decide) (by decide)

namespace Tail
variable {M} {L : ℝ[X]} (h : M.Tail L)
include h

theorem posP : 0 < L.eval M.seven.t := h.stripped.pos (M.upper_positive M.seven)
theorem posQ : 0 < L.eval M.sevenH.t := h.stripped.pos (M.upper_positive M.sevenH)

theorem cap : L.eval M.sevenH.t*(M.seven.t-M.D.w 4) <
    L.eval M.seven.t*(M.sevenH.t-M.D.w 4) := by
  have he := h.short
  have hp := sub_pos.mpr M.sp₀
  have hq := sub_pos.mpr (M.sp₀.trans M.order_pq)
  apply (Real.log_lt_log_iff (mul_pos h.posQ hp) (mul_pos h.posP hq)).mp
  rw [Real.log_mul h.posQ.ne' hp.ne',Real.log_mul h.posP.ne' hq.ne']
  unfold growth cost step changeLog at he
  linarith only [he]

theorem positive : 0 < L.coeff 2 := h.top.symm ▸ mul_pos M.hp (M.lead_pos true true)
end Tail

end
end SPR.N9.FreePin.Layout
