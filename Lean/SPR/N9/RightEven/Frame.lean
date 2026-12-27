import SPR.N9.TwinFee.Quote
import SPR.N9.PairWidth.Newton

/-!
# The reverse chart does not assume the forward spacing cap
-/
namespace SPR.N9.RightEven
noncomputable section

open SecPair PairJet

/-- Three interpolation nodes, two contacts and a movable pole.
The bound on m is non-strict at i to include a zero displacement. -/
structure Frame extends Span where
  α : ℝ
  i : ℝ
  Y : ℝ
  g : ℝ
  N : ℝ
  δ : ℝ
  W : ℝ
  m : ℝ
  low : 0 < α
  αi : α < i
  iY : i < Y
  Yg : Y < g
  gp : g < p
  pN : p < N
  Nδ : N < δ
  δq : δ < q
  qW : q < W
  im : i ≤ m
  mp : m < p

namespace Frame

variable (P : Frame)

theorem Yp : P.Y < P.p := P.Yg.trans P.gp
theorem ip : P.i < P.p := P.iY.trans P.Yp
theorem αp : P.α < P.p := P.αi.trans P.ip
theorem pp : 0 < P.p := P.low.trans P.αp
theorem Nq : P.N < P.q := P.Nδ.trans P.δq
theorem qp : 0 < P.q := P.pp.trans P.lt

def h := P.g - P.Y
def d := P.g - P.i
def L := P.δ - P.Y
def M := P.δ - P.i
def I := P.i - P.α
def V := P.q - P.i
def U := P.q - P.Y
def B := P.W - P.q

theorem hp : 0 < P.h := sub_pos.mpr P.Yg
theorem dp : 0 < P.d := sub_pos.mpr (P.iY.trans P.Yg)
theorem Lp : 0 < P.L := sub_pos.mpr (P.Yp.trans (P.pN.trans P.Nδ))
theorem Mp : 0 < P.M := sub_pos.mpr (P.ip.trans (P.pN.trans P.Nδ))
theorem Ip : 0 < P.I := sub_pos.mpr P.αi
theorem Vp : 0 < P.V := sub_pos.mpr (P.ip.trans P.lt)
theorem Up : 0 < P.U := sub_pos.mpr (P.Yp.trans P.lt)
theorem Bp : 0 < P.B := sub_pos.mpr P.qW

end Frame

end
end SPR.N9.RightEven
