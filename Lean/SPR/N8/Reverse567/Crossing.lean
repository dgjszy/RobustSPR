import SPR.N8.Reverse567.Stronger
import SPR.N8.Reverse567.OddBudget

/-!
# Both intermediate readings with the strengthened terminal cost
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

namespace Frame

variable {B : Frame} (H : B.Data)

def ratioE (B : Frame) (w : ℝ) := B.f*(B.δ-w)/(B.O-w)
def ceilingV (B : Frame) (w : ℝ) := 1-(B.Y-B.v)*(1-B.ratioE w)/(B.δ-B.v)
def gradient (B : Frame) (w : ℝ) := (B.xBound w-B.ceilingV w)/(B.x-B.v)
def center (B : Frame) (w : ℝ) := (B.Y-w)*B.valueAt w B.n

/-- All four inequalities of (240), before checking the crossing sign. -/
structure Cross (B : Frame) (w : ℝ) : Prop where
  lp : 0 < B.lower w
  lt : B.lower w < B.ceilingV w
  vt : B.ceilingV w < 1
  slope : 0 < B.gradient w
  cp : 0 < B.crossingCost w
  v : B.m w B.v < B.ceilingV w
  x : B.ceilingV w + (B.x-B.v)*B.gradient w < B.m w B.x
  intercept : B.lower w < B.center w
  cost : B.crossingCost w < B.center w - B.m w B.n

variable {w : ℝ} (P : B.Pivot w) (C : B.Coefficients)

include P

theorem Pivot.lowerPos : 0 < B.lower w :=
  div_pos (sub_pos.mpr (P.wi.trans B.iY)) (sub_pos.mpr (P.wi.trans B.iγ))

theorem Pivot.ratio (hc : B.Curved) : B.lower w < B.ratioE w := by
  have ho := sub_pos.mpr (P.wi.trans B.iO)
  have hg := sub_pos.mpr (P.wi.trans B.iγ)
  have hy := sub_pos.mpr (P.wi.trans B.iY)
  have ht := hc.tail P.pπ (P.wi.trans B.iY)
  rw [one_lt_div (mul_pos hy ho)] at ht
  rw [lower,ratioE,div_lt_div_iff₀ hg ho]
  linarith only [ht]

theorem Pivot.xOne : 1 < B.xBound w := by
  have hw := sub_pos.mpr (P.wi.trans B.ix)
  have hn := sub_pos.mpr (P.wi.trans B.i_n)
  have ho := sub_pos.mpr (P.wi.trans B.iO)
  have hp := P.oddPos
  have dix := sub_pos.mpr B.ix
  have dxk := sub_pos.mpr B.xk
  have dxY := sub_pos.mpr B.xY
  have dxO := sub_pos.mpr B.xO
  have dxn := sub_pos.mpr B.xn
  unfold xBound
  exact lt_add_of_lt_of_nonneg ((one_lt_div hw).mpr (sub_lt_sub_right B.xY _)) (by positivity)

include C

theorem Coefficients.vPrice : B.vBound w ≤ B.ceilingV w := by
  have ho := sub_pos.mpr (P.wi.trans B.iO)
  have hd := sub_pos.mpr (P.wi.trans B.iδ)
  have hv := sub_pos.mpr B.vδ
  unfold vBound ceilingV ratioE
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr C.even4) (mul_pos hd (sub_pos.mpr B.vY)).le]

include H

theorem Data.oneE : B.ratioE w < 1 := by
  rw [ratioE,div_lt_one (sub_pos.mpr (P.wi.trans B.iO))]
  have he := C.reserveNN P
  unfold reserve at he
  linarith only [he,mul_pos B.fp (H.excessPos P C)]

theorem Data.vOne : B.ceilingV w < 1 := by
  exact sub_lt_self _ (div_pos (mul_pos (sub_pos.mpr B.vY)
    (sub_pos.mpr (H.oneE P C))) (sub_pos.mpr B.vδ))

theorem Data.ratioV : B.ratioE w < B.ceilingV w := by
  unfold ceilingV
  rw [lt_sub_comm,div_lt_iff₀ (sub_pos.mpr B.vδ)]
  linarith only [mul_pos (sub_pos.mpr B.Yδ) (sub_pos.mpr (H.oneE P C))]

/-- Extract a single pair of masses and all four strict constraints. -/
theorem Data.cross (hc : B.Curved) : B.Cross w := by
  have hv := H.vOne P C
  have hx := sub_pos.mpr B.vx
  refine ⟨P.lowerPos,(P.ratio hc).trans (H.ratioV P C),hv,
    div_pos (sub_pos.mpr (hv.trans P.xOne)) hx,P.cost,
    (H.vUpper P).trans_le (C.vPrice P),?_,?_,?_⟩
  · rw [gradient,mul_div_cancel₀ _ hx.ne',add_sub_cancel]
    exact H.xLower P
  · rw [lower,← mul_one_div,center]
    exact mul_lt_mul_of_pos_left (H.atN P hc) (sub_pos.mpr (P.wi.trans B.iY))
  · rw [center,m,← mul_sub]
    exact H.costTight P hc

end Frame

end
end SPR.N8.Reverse567
