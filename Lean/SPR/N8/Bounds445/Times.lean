import SPR.N8.Bounds445.Orders

/-!
# Paired endpoints for the monotone functions T and δ
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem clip {a : ℕ} {x : ℝ} (k : Hi a x) (hx : x ≤ 1) :
    ∃ y : ℝ, x ≤ y ∧ y ≤ 1 ∧ Hi a y ∧ Hi (unit-a) (1-y) := by
  refine ⟨1-val (unit-a), by linarith only [(k.comp hx).le],
    sub_le_self _ (nn _), ⟨sub_nonneg.mpr (oneMinus _), ?_⟩, ?_⟩
  · have he := vsub_ge unit a
    rw [vone] at he
    exact sub_le_comm.mp he
  · rw [sub_sub_cancel]
    exact Hi.self _

theorem tm (G : Geometry) {w : ℝ} (hw : w ≤ G.b) :
    w * G.δ ≤ G.t * (1 - (1-w)*G.δ) := by
  linarith only [G.te, mul_nonneg (mul_nonneg (sub_nonneg.mpr hw) G.δp.le)
    (sub_nonneg.mpr (t1 G))]

theorem dm (G : Geometry) {v : ℝ} (hv : v ≤ G.t) :
    v ≤ G.δ * (G.b+(1-G.b)*v) := by
  have he := mul_nonneg (sub_nonneg.mpr hv) G.mp.le
  rw [← G.m_eq] at he
  linarith only [G.te, he]

include h

theorem tLo : Lo b.tLo P.G.t := by
  have hb := h.b.le.trans P.G.b1.le
  have hd : (1-val b.b)*P.G.δ ≤ 1 :=
    mul_le_one₀ (sub_le_self _ (nn _)) P.G.δp.le P.G.δ1.le
  exact h.t.best (lower ((Lo.self b.b).mul h.d)
    ((((Hi.self b.b).comp hb).mul h.d).comp hd) P.G.tpos.le (tm _ h.b.le))

theorem tHi : Hi b.tHi P.G.t := by
  obtain ⟨y,hy,_,hY,hY'⟩ := clip h.B P.G.b1.le
  have hd : (1-y)*P.G.δ ≤ 1 :=
    mul_le_one₀ (sub_le_self _ (P.G.bp.le.trans hy)) P.G.δp.le P.G.δ1.le
  refine h.T.best (((h.J.mul h.K).to P.G.tpos.le (kt _)).best
    ((hY.mul h.D).cross ((hY'.mul h.D).comp hd) P.G.tpos.le (t1 _) ?_))
  linarith only [P.G.te, mul_nonneg (mul_nonneg (sub_nonneg.mpr hy) P.G.δp.le)
    (sub_nonneg.mpr (t1 P.G))]

/-- The lower bound of T participates twice in the lower bound of δ.
The upper bound goes through its clipped value. -/
theorem times : Fits P b.times := by
  obtain ⟨v,hv,hv1,hv',hv''⟩ := clip h.tHi (t1 _)
  have hh : Lo (mixL b.b b.tHi) (P.G.b+(1-P.G.b)*v) := by
    apply cutLo Lo.one ((h.b.comp P.G.b1.le).mul hv'') (add_nonneg P.G.bp.le
      (mul_nonneg (sub_nonneg.mpr P.G.b1.le) hv'.nn))
    exact le_of_eq (by ring)
  refine { h with
    t := h.tLo
    T := h.tHi
    j := h.j.best (lower h.tLo h.K P.G.Jpos.le (kt _))
    k := h.k.best (lower h.tLo h.J P.G.kp.le ((kt _).trans_eq (mul_comm _ _)))
    d := h.d.best (lower (Lo.self b.tLo) (mixHi h.B (Hi.self b.tLo)
      P.G.b1.le (h.tLo.le.trans (t1 _))) P.G.δp.le (dm _ h.tLo.le))
    D := h.D.best (hv'.cross hh P.G.δp.le P.G.δ1.le ?_) }
  have he := mul_nonneg (sub_nonneg.mpr hv) P.G.mp.le
  rw [← P.G.m_eq] at he
  linarith only [P.G.te, he]

end Fits

end
end SPR.N8.Bounds445
