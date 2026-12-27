import SPR.N8.Limits445.Ratio

/-!
# Transferring the initial gap to the first double contact
-/

namespace SPR.N8.Chord445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (L : End B)

theorem early_low (C : Reading) : 0 < C.P.low C.P.τ := by
  have hw := C.P.head.trans (C.P.ra.trans C.P.aw)
  have hi := hw.trans (C.P.wf.trans C.P.fi)
  have hk := hw.trans (C.P.ws.trans (C.sx.trans (C.P.xb.trans C.P.bk)))
  exact mul_pos (mul_pos (mul_pos (sub_pos.mpr C.P.first) (sub_pos.mpr hi))
    (sub_pos.mpr hk)) (sub_pos.mpr (hw.trans (C.P.wδ.trans C.P.dn)))

include H L

theorem gap : (B.P.a-B.P.τ)*(B.P.w-B.P.τ)*(B.P.z-B.P.τ)*(B.P.j-B.P.τ) ≤
    B.data.E B.P.a := by
  have ha := B.P.head.trans B.P.ra
  have hw := ha.trans B.P.aw
  have hy := hw.trans (B.P.ws.trans B.sy)
  have hj := hw.trans B.P.wj
  apply le_trans _ (B.data.monoE B.P.tp ha.le)
  rw [H.gap]
  refine le_trans ?_ (le_add_of_nonneg_right (early_low B).le)
  rw [Basis.F,← neg_sub B.P.ρ,← neg_sub B.P.f,neg_mul_neg]
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hw
  have h₃ := sub_pos.mpr hy
  have h₄ := sub_pos.mpr hj
  have h₅ := sub_pos.mpr (ha.trans B.P.ar)
  have h₆ := sub_pos.mpr (hw.trans B.P.wf)
  have h₇ := sub_pos.mpr (hy.trans L.yg)
  gcongr
  · exact B.P.ar.le
  · exact B.P.wf.le
  · exact L.yg.le
  · exact B.P.jd

end
end SPR.N8.Chord445
