import SPR.N9.Return.Charge
import SPR.N9.Return.Corner

/-!
# Reflection at the product of the two seventh-cell marks
-/

namespace SPR.N9.Return

noncomputable section

open Polynomial Normal Ratio Bands

namespace Frame

variable (F : Frame)

theorem product_gap {x : ℝ} (hx : F.L < x) (hj : x < F.j) :
    step x F.q F.r + step x F.q F.s + step x F.q F.h + step x F.q F.l +
      (step x F.q F.α + step x F.q F.i + step x F.q F.k + step x F.q F.n) ≤
    step x F.q 0 + (step x F.q F.c + step x F.q F.d + step x F.q F.j + step x F.q F.z) +
      (step x F.q F.η + step x F.q F.B + step x F.q F.L + step x F.q F.o) := by
  have hm := F.mz.trans F.zq
  have hq := F.jy.trans (F.ym.trans hm)
  have hg := F.dh.trans (F.hL.trans hx)
  have hi := F.cs.trans F.sd
  have hu := F.dh.trans (F.hj.trans hq)
  have h₁ : 0 < (F.D.P true).eval x := by
    rw [F.valid.weak_eval]
    exact mul_pos (F.valid.lead true) (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr (hi.trans hg)) (sub_pos.mpr hg))
        (sub_neg.mpr hj)) (sub_neg.mpr (hj.trans (F.jy.trans (F.ym.trans F.mz)))))
  have h₂ : 0 < (F.D.P true).eval F.q := by
    rw [F.valid.weak_eval]
    exact mul_pos (F.valid.lead true) (mul_pos (mul_pos (mul_pos
      (sub_pos.mpr (hi.trans hu)) (sub_pos.mpr hu)) (sub_pos.mpr hq)) (sub_pos.mpr F.zq))
  have hn (t : ℝ) (ha : F.L < t) (hb : t < F.o) : (F.D.A true false).eval t < 0 := by
    have he := F.Bk.trans (F.kL.trans ha)
    have hd := F.ηξ.trans (F.ξi.trans (F.iA.trans (F.AB.trans he)))
    rw [F.valid.edge_eval]
    exact mul_neg_of_pos_of_neg (F.valid.top true false) (mul_neg_of_pos_of_neg
      (mul_pos (mul_pos (sub_pos.mpr hd) (sub_pos.mpr he)) (sub_pos.mpr ha)) (sub_neg.mpr hb))
  have h₃ := hn x hx (hj.trans (hq.trans F.qo))
  have h₄ := hn F.q (F.Ly.trans (F.ym.trans hm)) F.qo
  have hp := F.Lp.trans hx
  obtain ⟨he,⟨a,b⟩,c,d⟩ := balance hp F.last.pos
    ((F.valid.sheet false false).nonneg x hp.le) (F.last.zero false false (by decide)
      (by decide)) h₁ h₂ h₃ h₄
  rw [factor_growth (F.valid.w_order false).injective (F.valid.deg false)
    (F.valid.w_zero false) a c,factor_growth (F.valid.z_order false false).injective
    (F.valid.edge false false) (F.valid.root false false) b d,
    factor_growth (F.valid.w_order true).injective (F.valid.deg true) (F.valid.w_zero true)
      h₁.ne' h₂.ne',factor_growth (F.valid.z_order true false).injective
      (F.valid.edge true false) (F.valid.root true false) h₃.ne h₄.ne,
    Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four] at he
  exact he
end Frame
end
end SPR.N9.Return

