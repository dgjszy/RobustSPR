import SPR.N9.Twin66.Real
import SPR.N9.Chord66.Tight

/-!
# The common physical distances in the unit p−v
-/
namespace SPR.N9.Twin66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Hermite66
open SPR.N8.Middle (Width)
variable {L : Frame}

/-- Distances based at v. Both width polynomials may be quartic. -/
structure Gaps where
  V : ℝ
  A : ℝ
  b : ℝ
  d : ℝ
  X : ℝ
  Y : ℝ
  H : ℝ
  M : ℝ
  ω : ℝ
  ℓ : ℝ
  w : ℝ
  i : ℝ
  q : ℝ
  σ : ℝ
  ζ : ℝ
  dp : 0 < d
  db : d < b
  bA : b < A
  AV : A < V
  xp : 0 < X
  xy : X < Y
  yh : Y < H
  hm : H < M
  mp : M < 1
  yo : Y < ω
  op : ω < 1
  ip : 0 < i
  iw : i < w
  iq : i < q
  ql : q < ℓ
  l1 : ℓ < 1
  sp : 0 < σ
  s1 : σ < 1
  z1 : 1 ≤ ζ

namespace Gaps
variable (G : Gaps)

def e := G.b-G.d
def a := G.ζ*G.i/G.q
def R := G.a*G.ω
def B := G.i*(G.ζ-1)
def g := (G.A-G.b)/(G.A*G.e)
def δ := 1-G.Y/G.H

theorem bp : 0 < G.b := G.dp.trans G.db
theorem Ap : 0 < G.A := G.bp.trans G.bA
theorem vp : 0 < G.V := G.Ap.trans G.AV
theorem yp : 0 < G.Y := G.xp.trans G.xy
theorem hp : 0 < G.H := G.yp.trans G.yh
theorem mp₀ : 0 < G.M := G.hp.trans G.hm
theorem h1 : G.H < 1 := G.hm.trans G.mp
theorem y1 : G.Y < 1 := G.yh.trans G.h1
theorem op₀ : 0 < G.ω := G.yp.trans G.yo
theorem qp : 0 < G.q := G.ip.trans G.iq
theorem wp : 0 < G.w := G.ip.trans G.iw
theorem lp : 0 < G.ℓ := G.qp.trans G.ql
theorem q1 : G.q < 1 := G.ql.trans G.l1
theorem ep : 0 < G.e := sub_pos.mpr G.db
theorem gp : 0 < G.g := div_pos (sub_pos.mpr G.bA) (mul_pos G.Ap G.ep)
theorem zp : 0 < G.ζ := zero_lt_one.trans_le G.z1
theorem ap : 0 < G.a := div_pos (mul_pos G.zp G.ip) G.qp
theorem Rp : 0 < G.R := mul_pos G.ap G.op₀
theorem Bp : 0 ≤ G.B := mul_nonneg G.ip.le (sub_nonneg.mpr G.z1)

theorem aq : G.a*G.q = G.i+G.B := by
  rw [a,div_mul_cancel₀ _ G.qp.ne',B]
  ring

end Gaps

end
end SPR.N9.Twin66
