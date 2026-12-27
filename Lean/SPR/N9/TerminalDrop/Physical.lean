import SPR.N9.TerminalDrop.Refund

/-!
# Eliminating both unknown coefficients by comparing the same value at j
-/
namespace SPR.N9.FreePin.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal SPR.N8
open Terminal.Frame
variable (M : Layout)
open Fourth Filter Topology

theorem upper_at_j {L : Twin.Pair} (hv : (M.moved L).Live) :
    L.val (M.j-M.ω) < (M.j-M.z)*(M.j-M.x) := by
  have ht := M.firstTrace hv
  unfold Twin.Pair.val Twin.quad at *
  linarith only [ht]

theorem narrow_tail : (M.q-M.j)^2 < (M.j-M.z)*(M.j-M.x) := by
  obtain ⟨R,h⟩ := M.obtain_tail
  obtain ⟨L,hv,he⟩ := h.compare
  have hp := mul_pos (mul_pos (sub_pos.mpr M.jq) M.refund_pos) (M.pay_pos h he)
  exact (lt_add_of_pos_right _ hp).trans
    ((M.late_lower h he).trans_lt (M.upper_at_j hv))

theorem beyond : M.z + M.x + 2*M.q < 4*M.j := by
  have ht := M.narrow_tail
  have hp := sub_pos.mpr M.jq
  have hg := sub_pos.mpr M.xj
  by_contra! he
  have hh : M.j-M.z+(M.j-M.x) ≤ 2*(M.q-M.j) := by linarith only [he]
  have hc := pow_le_pow_left₀ (add_pos (sub_pos.mpr (M.zx.trans M.xj)) hg).le hh 2
  linarith only [hc,ht,sq_nonneg (M.x-M.z)]

open SPR.General

/-- This strict gap allows the full ordinary width through degree four. -/
theorem gap_of_realization {K : Box 9} {b : ℝ[X]} {d : Pattern}
    (R : Realization K b d) (h : direct d ∨ reciprocal d) :
    ∃ C : Layout, (C.q-C.j)^2 < (C.j-C.z)*(C.j-C.x) ∧ C.z+C.x+2*C.q < 4*C.j := by
  obtain ⟨C⟩ := h.elim (direct_chart R) (reciprocal_chart R)
  exact ⟨C,C.narrow_tail,C.beyond⟩

end
end SPR.N9.FreePin.Layout
