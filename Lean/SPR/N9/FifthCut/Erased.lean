import SPR.N9.FifthCut.Band

/-!
# Eliminate v by the same strict scalar criterion as for x
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section

open SPR.N8 Recover115
variable {D : Frame} (F : D.Fifth)

/-- The comparison contains only early roots up to u,β and the supplied cut t. -/
def possible (t : ℝ) :=
  ∀ z, 0 < z → z < D.β-F.u → 0 < F.piece t-F.paid*z^2 →
    F.constantPart t + Recover115.test (D.β-F.u) (F.residue t) (F.piece t) F.paid z <
      D.initial*(t-D.τ)

theorem eliminate (b : F.Budget) (hs : D.s < F.u) (hx : F.ξ < D.s)
    {t : ℝ} (ht : D.β < t) (h : F.ask t < D.initial*(t-D.τ)) : F.possible t := by
  have hu := F.uv.trans F.vb
  have hp := F.paid_pos b hs
  have hr : 0 < F.residue t :=
    mul_pos (mul_pos hp (sub_pos.mpr F.iu)) (sub_pos.mpr (hu.trans ht))
  have he : 0 < F.piece t := mul_pos (F.end_pos hs ht) (sub_pos.mpr D.τβ)
  have hm := (F.ask_lower b hs hx ht).trans h
  rw [F.expand] at hm
  have hq := (Recover115.criterion (m := 1+F.constantPart t-D.initial*(t-D.τ))
    (sub_pos.mpr hu) hr he hp).mp
  have hw := hq ⟨D.β-F.v,sub_pos.mpr F.vb,sub_lt_sub_left F.uv _,by
    rw [show D.β-F.u-(D.β-F.v)=F.v-F.u by ring]
    linarith only [hm]⟩
  intro z hz hzt hk
  linarith only [hw z hz hzt hk]

end
end SPR.N9.Twelve.Frame.Fifth
