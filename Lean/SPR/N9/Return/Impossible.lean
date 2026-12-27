import SPR.N9.Return.Reflect

/-!
# The reflection has opposite signs of strict growth
-/

namespace SPR.N9.Return

noncomputable section

open Polynomial Normal Ratio Bands

namespace Frame

variable (F : Frame)

include F in
theorem impossible : False := by
  let x := F.y*F.m/F.q
  have hq := F.last.pos
  have hx : F.L < x := by
    apply (lt_div_iff₀ hq).mpr
    exact (mul_lt_mul_of_pos_left F.qo F.Lp).trans F.costly
  have hj : x < F.j := by
    apply (div_lt_iff₀ hq).mpr
    exact F.span.trans (mul_lt_mul_of_pos_left F.zq F.jp)
  have hm := F.mz.trans F.zq
  have hn := F.nW.trans F.Wm
  have hl := F.ly.trans F.ym
  have he := hj.trans (F.jy.trans (F.ym.trans hm))
  have hp := F.Lp.trans hx
  have ht : x*F.q = F.y*F.m := div_mul_cancel₀ _ hq.ne'
  have h₁ := (straddle F.Lp hx he F.qo).not.mpr (ht.trans_gt F.costly).not_gt
  have h₂ := (inner (a := F.j) (b := F.z) hp he (mul_pos_of_neg_of_neg
    (sub_neg.mpr hj) (sub_neg.mpr (hj.trans (F.jy.trans (F.ym.trans F.mz)))))
    (mul_pos (sub_pos.mpr (F.jy.trans (F.ym.trans hm))) (sub_pos.mpr F.zq))).not.mpr
    (ht.trans_lt F.span).not_gt
  have h₃ := (inner (a := F.l) (b := F.n) hp he (mul_pos_of_neg_of_neg
    (sub_neg.mpr (hj.trans F.jl)) (sub_neg.mpr (hj.trans (F.jy.trans F.yn))))
    (mul_pos (sub_pos.mpr (hl.trans hm)) (sub_pos.mpr (hn.trans hm)))).mpr
    (((mul_lt_mul_of_pos_right F.ly (F.early.pos.trans F.yn)).trans
      (mul_lt_mul_of_pos_left hn F.early.pos)).trans_eq ht.symm)
  have h₄ := F.product_gap hx hj
  have hi := F.iA.trans (F.AB.trans (F.Bk.trans (F.kL.trans hx)))
  have ha := F.ηξ.trans (F.ξi.trans hi)
  have hs := F.sd.trans (F.dh.trans (F.hL.trans hx))
  linarith only [h₄,h₃,le_of_not_gt h₁,le_of_not_gt h₂,
    step_left he F.αp (F.αη.trans ha),step_left he F.rp (F.rc.trans (F.cs.trans hs)),
    step_left he F.cs hs,step_left he (F.ηξ.trans F.ξi) hi,
    step_left he F.Bk (F.kL.trans hx),step_left he F.dh (F.hL.trans hx)]

end Frame
end
end SPR.N9.Return

