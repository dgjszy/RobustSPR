import SPR.N9.SecondBill.Last
import SPR.N9.SecondBill.High
import SPR.N9.SecondBill.Low

/-!
# Use both comparisons on the same frame
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

def high (l : Bool) (F : ℝ) :=
  let x := account P l F (P.d * (F-P.g^2)) (P.g^2)
  let r := 4 * t P^2 * (P.q * P.g * H P * u P - P.h * delta P F)
  let z := x * 2 * both P l +
    Y P l * bound P * P.q^2 * P.d * t P * H P^2 * vol P * P.V * v P * E P * R₁ P
  z * u P^2 + Y P l * space P * bound P * b P * P.U * r * P.h * P.V *
    v P * P.L * E P * R₁ P

def low (l : Bool) (F : ℝ) :=
  let x := account P l F P.i 1
  let r := 3 * P.d * t P * (2 * P.q^2 * v P * H P * gap P - 3 * P.d * P.h * P.L * delta P F)
  x * 2 * P.q * v P * gap P * tail P l +
    Y P l * W P l * bound P * P.U * r * P.h * P.V * P.L * E P * R₁ P

def tests (l : Bool) (F : ℝ) :=
  0 ≤ High.form l P.h (D P) P.i (t P) (R P) (j P) F 1 ∧
  0 ≤ Low.form l P.h (D P) P.i (t P) (R P) (j P) F 1

-- Normalize distances before unfolding the two endpoint choices.
set_option maxHeartbeats 2000000 in
theorem transport (l : Bool) (F : ℝ) (h : tests P l F) :
    0 ≤ high P l F ∧ 0 ≤ low P l F := by
  have hd : P.h + D P = P.d := by unfold Frame.h D Frame.d; ring
  have hg : P.d + P.i = P.g := by unfold Frame.d; ring
  have hl : P.h + t P + R P = P.L := by unfold Frame.h t R Frame.L; ring
  have ht : t P + R P + j P = b P := by unfold t R j b Desk.b; ring
  have hv : P.d + t P = v P := by unfold Frame.d t v; ring
  have hV : P.d + b P = P.V := by unfold Frame.d b Desk.b Frame.V; ring
  have hu : P.h + t P = u P := by unfold Frame.h t u; ring
  have hU : P.h + b P = P.U := by unfold Frame.h b Desk.b Frame.U; ring
  have hp : P.g + t P = P.p := by unfold t; ring
  have hq : P.g + b P = P.q := Desk.bs P
  have hx : R P + j P = P.gap := by unfold R j Span.gap; ring
  have hm : v P + R P = P.M := by unfold v R Frame.M; ring
  have hl' : u P + R P = P.L := by rw [← hu,hl]
  simp only [tests,High.form,Low.form,Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one,
    hd,hg,ht,hv,hV,hU,hp,hq,hx,hu,hl',hm,mul_one,one_mul] at h
  simp only [high,low,account,← Table.rem, due,mul_one,one_mul]
  cases l <;> simp only [Bool.false_eq_true,if_true,if_false] at h <;> exact h

end Ledger

end
end SPR.N9.SecondBill
