import SPR.N9.Pane.Toll
import SPR.N9.Pane.Wall

/-!
# The displacement price with both contributions from the chord
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44

theorem spending {G : Geometry} (A : Pole44.Start G) {a : ℝ} (ha : allowance G ≤ a) :
    let x := (1-G.μ)/(G.b*G.μ) + 1/G.a
    let ρ := G.i/G.b
    G.w^2*((ρ-1)*x) ≤ (G.b-G.w)*(a-G.w*(ρ*x+a/G.a)) := by
  intro x ρ
  have hh : G.w*x*((G.i-G.w)/(G.b-G.w)) ≤ a*(1-G.w/G.a) :=
    A.tariff.le.trans (mul_le_mul_of_nonneg_right ha
      (sub_nonneg.mpr ((div_lt_one G.ap).mpr G.wa).le))
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr G.wb)] at hh
  have hi : ρ*G.b = G.i := div_mul_cancel₀ _ G.bp.ne'
  simp only [div_eq_mul_inv] at hh ⊢
  linarith only [hh,congrArg (fun t => G.w*x*t) hi]

theorem spare {G : Geometry} (A : Pole44.Start G) {a B : ℝ} (ha : allowance G ≤ a)
    (hb : G.b ≤ B) :
    let x := (1-G.μ)/(G.b*G.μ) + 1/G.a
    let ρ := G.i/G.b
    G.w^2 * (B*((ρ-1)*x)) ≤ (B-G.w)*(B*a-G.w*(B*(ρ*x+a/G.a))) := by
  intro x ρ
  have hx : 0 < x := add_pos
    (div_pos (sub_pos.mpr G.mu1) (mul_pos G.bp A.μp)) (one_div_pos.mpr G.ap)
  have hr : 1 < ρ := (one_lt_div G.bp).mpr G.bi
  have he := spending A ha
  have hu := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sq_nonneg G.w) (mul_nonneg (sub_pos.mpr hr).le hx.le)).trans he)
    (sub_pos.mpr G.wb)
  have hh := he.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hb G.w) hu)
  linarith only [mul_le_mul_of_nonneg_left hh (G.bp.le.trans hb)]

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem priceRate : Lo r.rate ((1-G.μ)/(G.b*G.μ) + 1/G.a) := by
  have he := h.cash.div h.B G.bp
  rw [div_div,mul_comm G.μ] at he
  exact he.add (Lo.one.div h.a G.ap)

theorem barrier : Hi r.barrier G.w := by
  have ht := h.priceRate
  have den := (h.rho.mul ht).add ((Lo.self r.alpha).div h.a G.ap)
  have he := (Lo.self r.B).mul
    ((h.rho.sub Hi.one ((one_lt_div G.bp).mpr G.bi).le).mul ht)
  have hn := (Lo.self r.B).mul den
  have hb := G.wb.trans_le h.B.le
  apply quadraticCap G.wp hb G.w1.le
  refine (mul_le_mul_of_nonneg_left he.le (sq_nonneg G.w)).trans ?_
  refine (spare h.toStart h.alpha.le h.B.le).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left hn.le G.wp.le) _) (sub_pos.mpr hb).le

theorem W : Hi r.W G.w := h.w.best (h.barrier.best h.wPart)
theorem e : Hi r.e G.V := h.ePart h.W
end Fits
end
end SPR.N9.Pane
