import SPR.N8.Bounds445.Boost
import SPR.N8.Bounds445.Margin

/-!
# Upper price and the two expressions for its product with u
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

/-- Two positive computed denominators and an active upper estimate. -/
structure Ready (c : Cell) : Prop where
  left : 0 < c.i
  right : c.w < unit
  active : c.base ≠ 0

def line (G : Geometry) (x y : ℝ) := x+(1-(1-G.b)*x)*y

theorem peakLine (G : Geometry) {l u x y : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    line G x y ≤ max (line G l y) (line G u y) := by
  unfold line
  rcases le_total 0 (1-(1-G.b)*y) with h|h
  · apply le_max_of_le_right
    linarith only [mul_nonneg (sub_nonneg.mpr hu) h]
  · apply le_max_of_le_left
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl) h]

theorem money₀ (P : Profile) :
    P.G.u*P.roof = P.G.t+P.G.u*P.G.V+P.G.U*P.G.ψ P.Q.σ := by
  have he : P.G.u*P.G.δ = P.G.t := mul_div_cancel₀ _ P.G.up.ne'
  have hh : P.G.u*P.G.m*P.G.F = P.G.U := by
    rw [mul_comm P.G.u,mu₀]
    exact mul_div_cancel₀ _ P.G.bp.ne'
  unfold Profile.roof
  linear_combination he + P.G.ψ P.Q.σ * hh

variable (R : Ready b)

include R h

theorem height : Hi b.height P.G.V := by
  have hh := h.f.div (h.w.comp P.G.w1.le) (Nat.sub_pos_iff_lt.mpr R.right)
  simpa only [Profile.f,div_div,Geometry.V] using! hh

theorem raw (d : ℕ) :
    line P.G (val d) (P.G.F*P.G.ψ P.Q.σ) ≤ val (b.raw d) := by
  have ht := h.boost R.left R.active
  have hx := (h.B.comp P.G.b1.le).mul (Lo.self d)
  have he : 1-(1-P.G.b)*val d ≤ val (unit-down (unit-b.B) d) := by
    exact (sub_le_sub vone.ge hx.le).trans (vsub_ge _ _)
  have hw := (((Hi.self (unit-down (unit-b.B) d)).mul h.cost).mul ht)
  unfold Cell.raw line
  rw [vadd]
  refine add_le_add le_rfl (le_trans ?_ hw.le)
  rw [mul_assoc (val _)]
  exact mul_le_mul_of_nonneg_right he (mul_nonneg P.G.Fp.le ht.nn)

theorem roof : Hi b.roof P.roof := by
  have he := (peakLine P.G (y := P.G.F*P.G.ψ P.Q.σ) h.d.le h.D.le).trans
    (max_le ((h.raw R b.d).trans (vle.mpr (le_max_left _ (b.raw b.D))))
      ((h.raw R b.D).trans (vle.mpr (le_max_right (b.raw b.d) _))))
  refine ⟨P.roof_pos.le,?_⟩
  unfold Cell.roof Profile.roof
  rw [vadd]
  unfold line at he
  rw [P.G.m_eq] at he
  linarith only [he,(h.height R).le]

theorem money : Hi b.money (P.G.u*P.roof) := by
  have hh := (h.T.add (h.width.mul (h.height R))).add
    (h.wide.mul (h.boost R.left R.active))
  exact (h.width.mul (h.roof R)).best
    (hh.to (mul_pos P.G.up P.roof_pos).le (money₀ P).le)

end Fits

end
end SPR.N8.Bounds445
