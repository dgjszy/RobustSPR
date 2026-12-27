import SPR.N8.Bounds445.Orders

/-!
# Preservation of the first root equation as a two-way constraint
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem m1 (G : Geometry) : G.m ≤ 1 := by
  rw [← G.m_eq]
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr G.b1.le) G.δp.le)

theorem mu₀ (G : Geometry) : G.m*G.u = G.b := div_mul_cancel₀ _ G.up.ne'

theorem mt (G : Geometry) {x : ℝ} (hx : x ≤ G.b) :
    x ≤ G.m * (x+(1-x)*G.J) := by
  have h₁ := mul_le_mul_of_nonneg_left G.ul.le G.mp.le
  rw [mu₀,Geometry.l₀] at h₁
  have h₂ := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr
    (mul_le_one₀ (m1 G) (sub_nonneg.mpr G.J1.le) (sub_le_self _ G.Jpos.le)))
  linarith only [h₁,h₂]

theorem ht₀ (P : Profile) :
    P.χ * (P.G.m * P.G.l₀-P.G.z*P.G.H) = P.G.H * (1-P.G.b) := by
  rw [mul_sub,← mul_assoc,← Early445.ht,← mul_assoc,χz]
  ring

theorem ht₁ (P : Profile) : 0 ≤ P.G.m * P.G.l₀-P.G.z*P.G.H :=
  nonneg_of_mul_nonneg_right ((mul_nonneg P.G.Hp.le
    (sub_nonneg.mpr P.G.b1.le)).trans_eq (ht₀ P).symm) P.χp

include h

theorem el : Lo b.el P.G.l₀ := mixLo h.b h.j P.G.b1.le P.G.J1.le
theorem eu : Hi b.eu P.G.l₀ := mixHi h.B h.J P.G.b1.le P.G.J1.le

theorem ml : Lo b.ml P.G.m := by
  have h₁ := cutLo Lo.one ((h.b.comp P.G.b1.le).mul h.D) P.G.mp.le P.G.m_eq.le
  exact h₁.best (lower (Lo.self b.b)
    (mixHi (Hi.self b.b) h.J (h.b.le.trans P.G.b1.le) P.G.J1.le)
    P.G.mp.le (mt _ h.b.le))

theorem mh : Hi b.mh P.G.m :=
  cutHi Hi.one ((h.B.comp P.G.b1.le).mul h.d) P.G.mp.le P.G.m_eq.ge

theorem toH : Lo b.toH P.G.H := by
  refine lower ((Lo.self b.q).mul (h.ml.mul h.el))
    ((h.b.comp P.G.b1.le).add (h.Z.mul (Hi.self b.q))) P.G.Hp.le ?_
  linarith only [mul_le_mul_of_nonneg_right h.q.le (ht₁ P),ht₀ P]

theorem fromH : Lo b.fromH P.χ :=
  lower (h.h.mul (h.B.comp P.G.b1.le)) ((h.mh.mul h.eu).sub (h.z.mul h.h)
    (sub_nonneg.mp (ht₁ P))) P.χp.le (ht₀ P).ge

theorem byH : Hi b.byH P.χ :=
  upper (h.H.mul (h.b.comp P.G.b1.le)) ((h.ml.mul h.el).sub (h.Z.mul h.H)
    (sub_nonneg.mp (ht₁ P))) h.Q (ht₀ P).le

theorem first : Fits P b.first :=
  { h with h := h.h.best h.toH, q := h.q.best h.fromH, Q := h.byH }

end Fits

end
end SPR.N8.Bounds445
