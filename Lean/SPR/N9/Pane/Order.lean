import SPR.N9.Pane.Direction
import SPR.N9.Pane.Fits

/-!
# Preservation under order and distance contraction
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem order : Fits G σ r.order := by
  have hi := h.i.best (h.b.to G.bi.le)
  have hb := h.b.best (h.z.to G.zb.le)
  have hB := h.B.best ((h.I.to G.bp.le G.bi.le).best
    ((h.z.comp (G.zb.trans G.b1).le).to G.bp.le G.ba.le))
  have hz := h.Z.best ((hB.to G.zp.le G.zb.le).best
    ((hi.comp G.i1.le).to G.zp.le (by linarith only [G.ia])))
  exact ⟨h.toTests,hi,h.I,hb,hB,h.j.best ((lowT hb h.d).to G.tj.le),h.J,
    h.d,h.D.best (highDelta hb h.J h.limJ),h.h,h.H,h.z,hz,h.w.best (hB.to G.wp.le G.wb.le),
    h.P,h.limI,(min_le_left _ _).trans h.limB,h.limJ,(min_le_left _ _).trans h.limD,h.limH,
    lt_of_le_of_lt (min_le_left _ _) h.limW⟩

theorem t : Lo r.t G.t := lowT h.b h.d
theorem T : Hi r.T G.t :=
  (h.J.to G.tpos.le G.tj.le).best (highT h.B h.D h.limB)
theorem limT : r.T ≤ unit := (min_le_left _ _).trans h.limJ

theorem m : Lo r.m G.m := by
  rw [← G.m_eq]
  exact ((h.b.comp G.b1.le).mul h.D).comp (sub_pos.mp (G.m_eq.trans_gt G.mp)).le

theorem M : Hi r.M G.m := by
  rw [← G.m_eq]
  exact ((h.B.comp G.b1.le).mul h.d).comp (sub_pos.mp (G.m_eq.trans_gt G.mp)).le

theorem v : Lo r.v G.v := h.t.div h.J G.Jpos
theorem V : Hi r.V G.v :=
  (Hi.one.to G.vp.le (G.vk.trans G.kl).le).best (h.T.cap h.j (G.vk.trans G.kl).le)

theorem lowL : Lo r.l G.l₀ := by
  rw [← G.l_eq]
  exact lowerJoin h.b h.j G.b1.le G.J1.le

theorem highL : Hi r.L G.l₀ := by
  rw [← G.l_eq]
  exact upperJoin h.B h.J G.b1.le G.J1.le

end Fits
end
end SPR.N9.Pane
