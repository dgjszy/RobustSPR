import SPR.N9.Twelve.Trade

/-!
# Comparing the last gap with the amplitude of the odd product
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound
variable (D : Frame)

namespace Live
variable {D} (h : D.Live)
include h

theorem last_payment :
    (D.n-h.last)*(h.last-D.α)*D.L.val h.last * D.bill h.last =
      D.g * (h.last*(h.last-D.β)*(h.last-D.ν)) * D.paid h.last := by
  have he := h.last_zero
  rw [comparison] at he
  replace he := eq_neg_of_add_eq_zero_left he
  rw [← neg_inj]
  apply Eq.trans _ (he.trans (congrArg Neg.neg (show
    D.g*D.odd h.last*D.high h.last =
      D.g * (h.last*(h.last-D.β)*(h.last-D.ν)) * D.paid h.last by
        unfold paid odd high
        ac_rfl)))
  rw [← neg_mul,← neg_mul,← neg_mul,neg_sub]
  unfold bill low P
  simp only [pow_two,mul_assoc,mul_left_comm,mul_comm]

theorem fee :
    (D.n-h.last)*(h.last-D.α)*D.L.val h.last <
      D.g * (h.last*(h.last-D.β)*(h.last-D.ν)) := by
  have hp := D.cheaper h.left
  have hν := D.νδ.trans h.left
  have hβ := D.βk.trans (D.kγ.trans (D.γν.trans hν))
  have ht := (D.αp.trans (D.ατ.trans (D.τr.trans (D.ra.trans (D.aρ.trans (D.ρη.trans
     (D.ηb.trans (D.bc.trans (D.cs.trans (D.sd.trans (D.dx.trans (D.xβ.trans (D.βh.trans
     (D.hν.trans D.νδ)))))))))))))).trans h.left
  have hs := mul_pos D.gp (mul_pos (mul_pos ht (sub_pos.mpr hβ)) (sub_pos.mpr hν))
  apply lt_of_mul_lt_mul_right _ (hp.1.trans hp.2).le
  rw [h.last_payment]
  exact mul_lt_mul_of_pos_left hp.2 hs
end Live

end
end SPR.N9.Twelve.Frame
