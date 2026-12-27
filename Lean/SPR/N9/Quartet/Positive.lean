import SPR.N9.Quartet.Order

/-!
# Nonnegativity at the genuine upper even end makes the other spectrum strict
-/

namespace SPR.N9.Quartet

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Plot

variable {L : Frame} (I : Plot L)

theorem upperOdd {t : ℝ} (ht : 0 < t) (hx : L.X₀ t < 0) :
    0 < L.Q.eval t := by
  have he : (L.D.Q true true).eval t = L.Q.eval t + L.X₀ t * L.E.eval t := by
    rw [Frame.Q,L.row,L.row,Frame.E,Data.W,eval_sub]
    ring
  have h := (L.ok.sheet true true).nonneg _ ht.le
  rw [he] at h
  linarith only [h,mul_neg_of_neg_of_pos hx (L.ok.pos false _ ht)]

theorem at_omega : 0 < L.Q.eval I.Ω := by
  have ho := L.ypos.trans I.yΩ
  have hd := L.dx.trans (L.xy.trans I.yΩ)
  have hc := L.cv.trans I.vΩ
  rcases le_or_gt I.Ω L.j with h|h
  · have ht : 0 ≤ L.T I.Ω := mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (mul_pos ho (sub_pos.mpr hc)) (sub_pos.mpr hd)).le (sub_nonpos.mpr h))
      (sub_nonpos.mpr (I.Ωl.trans L.lz).le)
    rw [L.gap,I.real]
    exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos (L.rightV I.yΩ))
      (I.corepos ho (L.τy.trans I.yΩ).ne' I.Ωw.ne)) (mul_nonneg ht (L.positive ho).le)
  apply upperOdd ho
  exact mul_neg_of_pos_of_neg (mul_pos (mul_pos
    (sub_pos.mpr (L.rv.trans I.vΩ)) (sub_pos.mpr (L.sv.trans I.vΩ)))
    (sub_pos.mpr (L.hj.trans h))) (sub_neg.mpr I.Ωl)

theorem at_end : 0 < L.Q.eval L.w := by
  have ht : 0 < L.T L.w := mul_pos (mul_pos (mul_pos
    (mul_pos L.wp (sub_pos.mpr (L.cv.trans (L.vp.trans L.pw))))
    (sub_pos.mpr (L.dj.trans (L.jl.trans L.lw))))
    (sub_pos.mpr (L.jl.trans L.lw))) (sub_pos.mpr L.zw)
  rw [L.gap,show L.S.eval L.w = 0 from L.last.zero _ _ (by decide) (by decide),zero_add]
  exact mul_pos ht (L.positive L.wp)

end Plot

end
end SPR.N9.Quartet

