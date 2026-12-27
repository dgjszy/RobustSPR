import SPR.N9.HighBill.Quadratic

/-!
# An affine function of the physical product before charging the tail
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven SecPair TwinFee

namespace Table
variable (P : Frame)

def startCost (two : Bool) :=
  u P * P.U * (1 + (P.N - P.p) * J P two) / (P.q * allowance P two)

def returned (two : Bool) :=
  if two then Desk.fee₁ P else Desk.fee₀ P

def intercept := Desk.a P * b P

theorem exact_cost (two : Bool) :
    returned P two = startCost P two + (Desk.area P - intercept P) * income P two := by
  have hx : returned P two = u P * P.U * P.fee (rate P two) (start P two) /
      (P.q * allowance P two) := by cases two <;> rfl
  have hs : P.fee (rate P two) (start P two) = 1 + (P.N - P.p) * J P two +
      P.B * (width P two / P.gap) := by
    change toll _ _ (K P two) (J P two) _ = _
    have hg := P.pos
    unfold toll width
    field_simp
    unfold Span.gap
    ring
  have hz : Desk.area P - intercept P = Desk.a P * P.B := by
    unfold Desk.area intercept b Desk.b Frame.B
    ring
  rw [hx,hs,hz,startCost,income]
  have ha := Desk.ap P
  have hd := P.pos
  have hq := P.qp
  have hu := allowance_pos P two
  field_simp

def drift := P.d / (P.V * P.g^2)

def cap (two moving : Bool) (F : ℝ) :=
  if moving then Desk.upper P F
  else if two then 1 + max P.i (Desk.k P) / P.V else 1

def speed (moving : Bool) := if moving then drift P else 0

def premium (two : Bool) := if two then Desk.k P * Desk.t P / P.q^2 else 0

theorem change (two moving : Bool) (F X : ℝ) :
    cap P two moving F = cap P two moving X + (F - X) * speed P moving := by
  cases moving <;> simp only [cap,speed,Bool.false_eq_true,if_false,if_true]
  · ring
  unfold Desk.upper drift
  ring

end Table

end
end SPR.N9.HighBill
