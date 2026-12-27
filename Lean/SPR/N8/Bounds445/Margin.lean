import SPR.N8.Bounds445.First

/-!
# Two decompositions of the margin before the third contact
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Early445

theorem sp (G : Geometry) : 0 < shift G := div_pos (sub_pos.mpr G.tj) (pos G)

theorem s1 (G : Geometry) : shift G ≤ 1 := by
  rw [shift, div_le_one (pos G)]
  linarith only [G.az, G.tpos, mul_nonneg G.ap.le (sub_nonneg.mpr G.J1.le),
    show (G.a+G.z)*G.J = G.J by rw [G.az, one_mul]]

theorem compare (G : Geometry) {x : ℝ} (hx : x ≤ G.J) :
    x-G.t ≤ shift G * (G.a+(1-G.a)*x) := by
  have he : shift G * (G.a+G.z*G.J) = G.J-G.t := div_mul_cancel₀ _ (pos G).ne'
  have ht := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr
    (mul_le_one₀ (s1 G) G.zp.le (z1 G)))
  rw [show 1-G.a = G.z by linarith only [G.az]]
  linarith only [he,ht]

theorem gr₀ (P : Profile) : ratio P.G * (1-P.G.b+P.r) = P.χ := by
  rw [Early445.first]
  exact div_mul_cancel₀ _ (add_pos (sub_pos.mpr P.G.b1) P.rpos).ne'

theorem g₀ (G : Geometry) : G.b * ratio G = G.q := mul_div_cancel₀ _ G.bp.ne'

theorem s₀ (G : Geometry) : G.b * (shift G/G.u) = G.m * shift G := by
  unfold Geometry.m
  ring

include h

theorem gap : Lo b.gap (P.G.a-P.G.b) := h.a.sub h.B P.G.ba.le
theorem width : Hi b.width P.G.u := mixHi h.B h.T P.G.b1.le (t1 _)

theorem offset : Lo b.offset (shift P.G) :=
  by
    have hu := mixHi h.A (Hi.self b.j) P.G.a1.le (h.j.le.trans P.G.J1.le)
    exact lower (cutLo (Lo.self b.j) h.T (mul_nonneg (sp P.G).le hu.nn)
      (compare _ h.j.le)) hu (sp P.G).le le_rfl

theorem spread : Lo b.spread (shift P.G/P.G.u) := h.offset.div h.width P.G.up
theorem gr : Lo b.gr (ratio P.G) :=
  lower h.q ((h.b.comp P.G.b1.le).add h.R) (div_pos P.G.qp P.G.bp).le (gr₀ P).ge

theorem used : Lo b.used P.G.q := (h.b.mul h.gr).to (g₀ _).le
theorem mult : Lo b.mult (1+(P.G.a-P.G.b)*ratio P.G) :=
  Lo.one.add (h.gap.mul h.gr)

theorem cut : Lo b.cut (P.G.m*shift P.G) :=
  (h.ml.mul h.offset).best ((h.b.mul h.spread).to (s₀ _).le)

theorem loss : Lo b.loss ((P.G.m-P.G.z*P.G.H)*(P.G.J-P.G.t)) := by
  have hr : Lo (b.j-high b.eu b.D) (P.G.m*(P.G.J-P.G.t)) :=
    cutLo h.j (h.eu.mul h.D) (mul_nonneg P.G.mp.le (sub_nonneg.mpr P.G.tj.le))
      (Early445.spread P.G).ge
  have ht := (h.Z.mul h.H).discount h.ml
    (sub_nonneg.mpr ((div_le_one P.G.mp).mpr P.early.offset.le)) le_rfl
  apply (hr.mul ht).to
  exact le_of_eq (by have hp := P.G.mp; field_simp)

theorem mu : Hi b.mu P.G.μ := by
  have hl := Early445.offset P.G
  rw [reduction] at hl
  exact cutHi Hi.one (((h.h.add h.loss).to (show P.G.H+
      (P.G.m-P.G.z*P.G.H)*(P.G.J-P.G.t) ≤ 1-P.G.μ by linarith only [P.early.room])).best
    ((h.used.add (h.cut.mul h.mult)).to (by linarith only [hl])))
    P.early.μp.le (by linarith)

end Fits

end
end SPR.N8.Bounds445
