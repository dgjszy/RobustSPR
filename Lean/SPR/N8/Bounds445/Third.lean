import SPR.N8.Bounds445.Poles
import SPR.N8.Bounds445.Head

/-!
# Two upper comparisons for the same third contact
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

theorem fw (P : Profile) : P.f*P.G.b = P.G.w := div_mul_cancel₀ _ P.G.bp.ne'

theorem linear₀ (P : Profile) {e : ℝ} (he : P.G.μ * Early445.alpha P.G ≤ e) :
    P.G.w * (P.G.i/P.G.b * P.G.rate P.G.w + e) ≤ P.G.a * e := by
  have he' := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr P.G.wa.le)
  have hl := Early445.linear P.early
  have hb := P.G.bp
  apply le_of_mul_le_mul_right _ hb
  field_simp
  linarith only [hl,mul_le_mul_of_nonneg_right he' hb.le]

theorem main₀ (P : Profile) {a e : ℝ} (ha : P.G.a ≤ a)
    (he : P.G.μ * Early445.alpha P.G ≤ e) :
    P.f * (P.G.rate P.G.w*(P.G.i-P.G.w)+e*(a+(P.G.b-P.G.w))) ≤ a*e := by
  have hl := Early445.main P.early
  have hu := mul_le_mul he (sub_le_sub ha (le_refl P.G.w))
    (sub_nonneg.mpr P.G.wa.le) ((mul_pos P.early.μp
      (Early445.positive P.early)).le.trans he)
  have hb := P.G.bp
  unfold Profile.f
  field_simp
  linarith only [hl,mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr P.G.wb.le)]

include h

theorem fee : Hi b.fee (P.G.μ*Early445.alpha P.G) := h.mu.mul h.alpha

theorem wHi : Hi b.wHi P.G.w :=
  h.w.best ((h.A.mul (Hi.self b.fee)).cross ((h.rho.mul h.rate).add (Lo.self b.fee))
    P.G.wp.le P.G.w1.le (linear₀ P h.fee.le))

theorem fHi : Hi b.fHi P.f :=
  h.f.best (((Hi.self b.A).mul (Hi.self b.fee)).cross
    ((h.rate.mul (h.i.sub h.wHi P.G.wi.le)).add
      ((Lo.self b.fee).mul ((Lo.self b.A).add (h.b.sub h.wHi P.G.wb.le))))
    P.fp.le P.f1.le (main₀ P h.A.le h.fee.le))

theorem wTop : Hi b.wTop P.G.w :=
  (h.B.to P.G.wp.le P.G.wb.le).best
    (h.wHi.best ((h.B.mul h.fHi).to P.G.wp.le ((mul_comm _ _).trans (fw P)).ge))

theorem slope : Hi b.slope P.G.F := by
  have hr := h.rho
  have hp : 0 < b.rho := lt_of_lt_of_le (by decide : 0 < unit) (le_max_left _ _)
  exact (h.mu.mul (Hi.one.add (h.alpha.div hr hp))).to P.G.Fp.le (Early445.slope P.early)

end Fits

end
end SPR.N8.Bounds445
