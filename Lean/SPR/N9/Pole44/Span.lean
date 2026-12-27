import SPR.N9.Pole44.Board
import SPR.N8.Lower445.Chord

/-!
# The more distant early reading on the same lower even quartic
-/
namespace SPR.N9.Pole44
noncomputable section

open SPR.N8 SPR.N8.Scale44 SPR.N8.Shared44 Polynomial

/-- The late-root charge at the third upper-even contact. -/
def rate (w x : ℝ) := x / (1 + w*x)
def span (G : Geometry) :=
  rate G.w G.d + rate G.w G.y + (G.a-G.w)*rate G.w G.d*rate G.w G.y

theorem rate_pos {w x : ℝ} (hw : 0 < w) (hx : 0 < x) : 0 < rate w x :=
  div_pos hx (add_pos zero_lt_one (mul_pos hw hx))

theorem span_pos (G : Geometry) : 0 < span G :=
  add_pos (add_pos (rate_pos G.wp G.dp) (rate_pos G.wp G.yp))
    (mul_pos (mul_pos (sub_pos.mpr G.wa) (rate_pos G.wp G.dp)) (rate_pos G.wp G.yp))

namespace Coord
variable (B : Coord)

theorem step {x v : ℝ} (hx : 0 < x) (he : x * (v - B.P.s) = B.R) :
    (v - B.P.w) / (v - B.P.a) = 1 / (1 + (B.G.a - B.G.w) * rate B.G.w x) := by
  rw [B.unit_ratio hx.ne' (B.far B.w he) (B.far B.a he)]
  have ha := B.G.ap
  have hw := B.G.wp
  have hh := add_pos zero_lt_one (mul_pos (sub_pos.mpr B.G.wa) (rate_pos hw hx))
  rw [div_eq_div_iff (by positivity) hh.ne', rate]
  field_simp
  ring

theorem center (x t : ℝ) (h : B.R * x = B.P.s - t) :
    B.G.Δ * (t-B.P.τ) = B.R*(1-x*B.G.Δ) := B.coordinates.first h

theorem refined (h : B.P.low B.P.a < B.P.low B.P.w) : span B.G < B.G.m0 := by
  have hh := Lower445.attenuation B.P.toPositions (B.P.head.trans B.P.ra) B.P.aw
    (B.P.wf.trans B.P.fi) (show 1 * B.P.low B.P.a < B.P.low B.P.w from (one_mul _).trans_lt h)
  rw [B.step B.G.dp B.d,B.step B.G.yp B.y,one_mul] at hh
  have ha := sub_pos.mpr B.G.wa
  have hd := add_pos zero_lt_one (mul_pos ha (rate_pos B.G.wp B.G.dp))
  have hy := add_pos zero_lt_one (mul_pos ha (rate_pos B.G.wp B.G.yp))
  rw [← mul_div_assoc,← mul_div_assoc,lt_div_iff₀ hy,mul_one,mul_one,lt_div_iff₀ hd] at hh
  have ht : 0 < 1 - B.G.a*B.G.Δ :=
    sub_pos.mpr ((mul_lt_of_lt_one_right B.G.ap B.G.D1).trans B.G.a1)
  have h₁ := mul_lt_mul_of_pos_left hh B.G.Δp
  simp only [← mul_assoc,B.center _ _ B.a,B.center _ _ B.w] at h₁
  rw [Geometry.m0,lt_div_iff₀ ht]
  apply lt_of_mul_lt_mul_left _ (mul_pos B.rp ha).le
  unfold span
  linarith only [h₁]

end Coord

theorem Chart.refined (C : Chart) : span C.board.G < C.board.G.m0 := by
  apply C.board.refined
  have he (x : ℝ) : (C.F false).eval x = -(C.lead true false * C.place.low x) := by
    rw [C.lower_F,Lower44.quartic,Bridge112.Positions.low]
    change _ = -(C.lead true false * ((x-C.α)*(C.i-x)*(C.k-x)*(C.n-x)))
    ring
  have hh := C.below (C.ρc.trans C.cw) (C.wξ.trans C.ξπ)
  have h := C.lowRise (C.ab.trans (C.bc.trans C.cw)).le hh
  rw [he,he,neg_lt_neg_iff] at h
  exact lt_of_mul_lt_mul_left h (C.lp _ _).le
end
end SPR.N9.Pole44
