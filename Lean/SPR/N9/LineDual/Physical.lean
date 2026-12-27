import SPR.N9.LineDual.Test
import SPR.N9.LineDual.Height

/-!
# A three-inequality obstruction from positions alone

Both the size of the multiplier and its first derivative disappear.
The remaining scalar conditions use no hidden fitted parameters.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open Polynomial SixthLine Terminal Terminal.Frame Filter Topology
variable (M : Layout) {w t c R : ℝ}

def pricedShape := shape (M.D.w 2) (M.D.w 4) (M.D.w 7) M.low.t M.high.t M.six.t

def pricedSlope :=
  SixthLine.slope (M.D.w 2) (M.D.w 4) (M.D.w 7) M.low.t M.high.t M.six.t M.five.t

def lineCut (c R : ℝ) :=
  LineDual.Cut (M.pricedShape M.five.t) (M.pricedShape M.fourH.t) M.pricedSlope
    (M.five.t - M.fourH.t) (M.D.w 6 - M.five.t) c R

def lineRadius (w : ℝ) :=
  let y := M.D.w 7 - M.five.t
  Real.sqrt (y * (y + w)) + Real.sqrt (2 * w ^ 2)

/-- Unlike sixth_cost, no hypothesis on the sign of the tangent error
at the fifth mark is needed. -/
theorem reject_line (hw : 0 < w) (he : w ^ 2 ≤ M.lengthH * M.lengthM)
    (hr : 0 < R) (hR : R ≤ M.lineRadius w)
    (ht : M.D.w 7 ≤ t) (hp : t ≤ M.seven.t) (hc : M.covers c t) :
    ¬ M.lineCut c R := by
  obtain ⟨L, H⟩ := M.obtain_tail
  obtain ⟨hb, hv, hx, hm, _⟩ := M.sixth_order
  have hj := M.five.right 7 (by decide) (by decide)
  have hu := hb.trans hv
  have ha := M.order_ab.trans hb
  have hvh := hv.trans hx
  obtain ⟨h₀, h₁⟩ := H.sixth_minimum
  have hl := M.ok.mono 7 8 (by decide) (by decide) (by decide)
  have h₂ := multiplier_mem (j := M.D.w 7) M.ok.lead.le hl.le (M.ok.widths true)
  have hi := M.fourH.left 2 (by decide) (by decide)
  have hk := M.fourH.left 4 (by decide) (by decide)
  have hd := shape_rate (hi.trans hv) (hk.trans hv) hj (ha.trans hv) hu (hx.trans hm)
  have hg := shape_pos (hi.trans hv) (hk.trans hv) hj (ha.trans hv) hu (hx.trans hm)
  have hh := shape_pos hi hk (hv.trans hj) ha hb (hvh.trans hm)
  have hm' := H.root_floor hw he (hk.trans hv).le hj.le
  have hf : L.coeff 2 * R ^ 2 ≤ L.eval M.five.t :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR 2) H.positive.le).trans hm'.le
  exact LineDual.reject H.bound.degree ⟨M.fourH.pos, hv.trans hj⟩ ⟨M.five.pos, hj⟩
    hv hx h₂ hd hg hh.le h₀ h₁ (H.line_height ht hp hc) hr H.positive.le hf
    (H.bound.nonneg _ (add_pos M.five.pos hr).le)

end
end SPR.N9.FreePin.Layout
