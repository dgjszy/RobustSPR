import SPR.N8.Units33.Physical

/-!
# The three upper - even observations keep the same physical gain
-/

namespace SPR.N8.Data33

noncomputable section

namespace Valid

variable {B : Frame} (H : Valid B)

include H

set_option maxHeartbeats 1000000 in
-- Clear all physical root factors in the contact identity.
theorem read_y :
    B.response B.y = B.U B.y * B.phi B.y * B.oddRatio B.y *
      ((B.y - B.A) / (B.y - B.k)) * ((B.y - B.γ) / (B.y - B.n)) * (B.δ - B.y) := by
  have h₁ := sub_pos.mpr (H.cv.trans (H.vx.trans H.xy))
  have h₂ := sub_pos.mpr (H.ξv.trans (H.vx.trans H.xy))
  have h₃ := sub_pos.mpr (H.ηv.trans (H.vx.trans H.xy))
  have h₄ := sub_pos.mpr H.ky
  have h₆ := sub_pos.mpr (H.yj.trans H.jl)
  have h₇ := sub_pos.mpr H.ny
  have h₈ := sub_pos.mpr H.Ay
  have hg := H.gp
  have hG := H.Gp
  have hy := H.yp
  have e := H.atY
  unfold Frame.P Frame.X Frame.F Frame.C Frame.minus at e
  unfold Frame.U Frame.response Frame.oddRatio Frame.θ Frame.phi
  rw [← neg_sub B.y B.h]
  have hh := sub_pos.mpr (H.hn.trans H.ny)
  field_simp
  linarith only [e]

set_option maxHeartbeats 1000000 in
-- Clear all physical root factors in the contact identity.
theorem read_end {t : ℝ} (ht : t = B.p ∨ t = B.q) :
    B.response t = B.U t * B.phi t * (B.γ - t) * ((B.δ - t) / (B.N - t)) := by
  have hpq := H.pN.trans (H.Nd.trans H.dq)
  have hy : B.y < t := ht.elim (fun h => h.symm ▸ H.yp') (fun h => h.symm ▸ H.yp'.trans hpq)
  have hl : t < B.l := ht.elim (fun h => h.trans_lt (hpq.trans H.ql)) (fun h => h.trans_lt H.ql)
  have hn : B.N ≠ t := ht.elim (fun h => h.symm ▸ H.pN.ne') (fun h => h.symm ▸ (H.Nd.trans H.dq).ne)
  have e : B.K t = 0 := ht.elim (fun h => h.symm ▸ H.atP) (fun h => h.symm ▸ H.atQ)
  have ha := H.Ay.trans hy
  have h₁ := sub_pos.mpr (H.ci.trans (H.iA.trans ha))
  have h₂ := sub_pos.mpr (H.ξi.trans (H.iA.trans ha))
  have h₃ := sub_pos.mpr ha
  have h₄ := sub_ne_zero.mpr hn
  have h₅ := sub_pos.mpr (H.hn.trans (H.ny.trans hy))
  have h₆ := sub_pos.mpr hl
  have h₇ := H.yp.trans hy
  unfold Frame.K Frame.X Frame.F Frame.C Frame.plus at e
  unfold Frame.U Frame.response Frame.phi
  rw [← neg_sub t B.h]
  field_simp
  linarith only [e]

end Valid

end
end SPR.N8.Data33
