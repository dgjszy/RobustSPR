import SPR.N8.Chord.Layout

/-!
# Three initial contacts with a common upper even end

At a,b the lower odd end is selected. At w the upper end is selected.
The two end polynomials differ by an increasing ordinary cubic.
-/

namespace SPR.N8.Bridge112

open Polynomial

noncomputable section

/-- Positions used by the initial comparison, with the original even normalization. -/
structure Positions extends toBands : Back.Layout where
  w : ℝ
  cw : c < w
  ws : w < s
  wf : w < f
  g : ℝ
  gp : 0 < g

namespace Positions

variable (P : Positions)

def A (t : ℝ) := (t-P.r)*(P.s-t)*(P.h-t)*(P.l-t)*(P.f-t)*(P.γ-t)*(P.δ-t)
def B (t : ℝ) := t*(P.d-t)*(P.j-t)
def M (t : ℝ) := P.g*(P.β-t)*(P.N-t)
def E (t : ℝ) := P.A t*(t-P.ρ)
def T (t : ℝ) := P.B t*(t-P.c)
def H (t : ℝ) := P.M t*(P.η-t)

theorem aw : P.a < P.w := P.ab.trans (P.bc.trans P.cw)
theorem bw : P.b < P.w := P.bc.trans P.cw
theorem ew : P.η < P.w := P.eb.trans P.bw
theorem rw' : P.r < P.w := P.ra.trans P.aw
theorem wp : 0 < P.w := P.ap.trans P.aw
theorem wd : P.w < P.d := P.ws.trans P.sd
theorem wβ : P.w < P.β := P.wd.trans (P.dx.trans P.xb)
theorem wg : P.w < P.γ := P.wβ.trans (P.bk.trans P.kg)
theorem wn : P.w < P.N := P.wg.trans P.gn
theorem dh : P.d < P.h := P.dx.trans P.xh
theorem wh : P.w < P.h := P.wd.trans P.dh
theorem wj : P.w < P.j := P.wh.trans P.hj
theorem wl : P.w < P.l := P.wj.trans P.jl
theorem wδ : P.w < P.δ := P.wj.trans_le P.jd
theorem rwρ : P.ρ < P.w := P.re.trans P.ew

theorem posA {x : ℝ} (ha : P.r < x) (hw : x ≤ P.w) : 0 < P.A x := by
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (sub_pos.mpr ha) (sub_pos.mpr (hw.trans_lt P.ws))) (sub_pos.mpr (hw.trans_lt P.wh)))
    (sub_pos.mpr (hw.trans_lt P.wl))) (sub_pos.mpr (hw.trans_lt P.wf)))
    (sub_pos.mpr (hw.trans_lt P.wg))) (sub_pos.mpr (hw.trans_lt P.wδ))

theorem posM {x : ℝ} (hw : x ≤ P.w) : 0 < P.M x :=
  mul_pos (mul_pos P.gp (sub_pos.mpr (hw.trans_lt P.wβ))) (sub_pos.mpr (hw.trans_lt P.wn))

theorem posB {x : ℝ} (hx : 0 < x) (hw : x ≤ P.w) : 0 < P.B x :=
  mul_pos (mul_pos hx (sub_pos.mpr (hw.trans_lt P.wd))) (sub_pos.mpr (hw.trans_lt P.wj))

theorem Ew : 0 < P.E P.w := mul_pos (P.posA P.rw' le_rfl) (sub_pos.mpr P.rwρ)
theorem Tw : 0 < P.T P.w := mul_pos (P.posB P.wp le_rfl) (sub_pos.mpr P.cw)
theorem Mw : 0 < P.M P.w := P.posM le_rfl

end Positions

/-- The upper odd width has nonnegative derivative at the actual third contact. -/
structure Data extends Positions where
  D : ℝ → ℝ
  e : ℝ
  diff : HasDerivAt D e w
  ep : 0 ≤ e
  firstEq : toPositions.E a = toPositions.T a * toPositions.H a
  secondEq : toPositions.E b = toPositions.T b * toPositions.H b
  thirdEq : toPositions.E w = toPositions.T w * (toPositions.H w + D w)
  nonneg : ∀ t, 0 < t → 0 ≤ toPositions.E t - toPositions.T t * (toPositions.H t + D t)

end
end SPR.N8.Bridge112
