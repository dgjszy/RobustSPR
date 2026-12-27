import SPR.N9.Pane.Allowance

/-!
# Raising the common allowance in both tariffs
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
namespace Start

theorem monotone_fee {G : Geometry} (A : Pole44.Start G) {a : ℝ} (ha : allowance G ≤ a) :
    G.V*((1-G.μ)/G.μ*(G.i/G.b)+(G.i+G.b*G.z*a)/G.a) ≤ a := by
  have hu : 0 < 1-G.V*G.b*G.z/G.a := by
    rw [sub_pos,div_lt_iff₀ G.ap,one_mul,Geometry.V]
    have hb := G.bp
    have hw := sub_pos.mpr G.w1
    field_simp
    unfold Geometry.a
    have hh := G.wa
    unfold Geometry.a at hh
    linarith only [hh]
  have h := A.full_rate
  have ht := mul_le_mul_of_nonneg_right ha hu.le
  simp only [div_eq_mul_inv] at ht h ⊢
  linarith only [h,ht]
end Start

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem fee : Hi r.fee G.V := by
  have u := (h.cash.mul h.rho).add
    ((h.i.add ((h.b.mul h.z).mul (Lo.self r.alpha))).div h.a G.ap)
  apply ceiling (Hi.self r.alpha) u G.Vp.le
  · simpa only [Nat.cast_ofNat] using h.V₃.le
  exact Start.monotone_fee h.toStart h.alpha.le

theorem ePart {W : ℕ} (hw : Hi W G.w) :
    Hi (min r.fee (Cell.limit 3 W (down r.b (unit-W)))) G.V := by
  apply h.fee.best
  apply ceiling hw (h.b.mul (hw.comp G.w1.le)) G.Vp.le
  · simpa only [Nat.cast_ofNat] using h.V₃.le
  exact (div_mul_cancel₀ _ (mul_pos G.bp (sub_pos.mpr G.w1)).ne').le

theorem wPart :
    Hi (cap (high r.B r.fee) (unit+high r.B r.fee)) G.w := by
  have a := h.B.mul h.fee
  apply (Hi.self _).cross (Lo.one.add (Lo.self _)) G.wp.le G.w1.le
  linarith only [G.we,mul_nonneg (sub_nonneg.mpr a.le) (sub_pos.mpr G.w1).le]

end Fits
end
end SPR.N9.Pane
