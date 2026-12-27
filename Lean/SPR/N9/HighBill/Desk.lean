import SPR.N9.HighBill.Unit

/-!
# Clear the two secants on the same frame
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven
namespace Table

variable (P : Frame)

def b := Desk.b P
def u := P.p - P.Y
def v := P.p - P.i
def t := P.p - P.g
def R := P.δ - P.p
def j := P.q - P.δ

theorem up : 0 < u P := sub_pos.mpr P.Yp
theorem vp : 0 < v P := sub_pos.mpr P.ip
theorem tp : 0 < t P := sub_pos.mpr P.gp
theorem rp : 0 < R P := sub_pos.mpr (P.pN.trans P.Nδ)
theorem jp : 0 < j P := sub_pos.mpr P.δq

def deficit := P.h * P.V * P.L * v P * (1 - Desk.z P)
def bound := P.V * P.d * ((P.d + P.L) * P.V + P.h * P.L) * (P.M + P.i) +
  P.i * P.L * P.M * (P.V^2 + P.h * P.V + P.d * P.h)

def base (two : Bool) := P.V * P.q + P.U * (P.V + if two then P.q + P.q else P.q)
def side (two : Bool) := if two then (v P)^2 else v P
def sec (two : Bool) := P.p * side P two +
  P.U * (if two then P.V^2 + P.p * (v P + P.V) else P.V + P.p)

def w := t P * R P
def s := P.g * j P + t P * P.gap + t P * P.gap - w P
def den := t P * (s P + w P + R P * P.gap)

def first (two : Bool) := u P * s P * base P two * P.p * side P two +
  P.U * w P * sec P two * P.q * P.V
def last (two : Bool) := P.U * sec P two * P.q * P.V

theorem sign : 0 < s P := by
  have g := Desk.gp P
  have a := tp P
  have c := jp P
  have e := P.pos
  have h : P.gap = R P + j P := by unfold SecPair.Span.gap R j; ring
  unfold s w
  linarith only [mul_pos g c,mul_pos a c,mul_pos a e,congrArg (t P * ·) h]

end Table

end
end SPR.N9.HighBill
