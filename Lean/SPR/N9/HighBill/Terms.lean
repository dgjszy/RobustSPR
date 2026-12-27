import SPR.N9.HighBill.Deficit

/-!
# Apply the four sign tests to the actual positive gaps
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven SecPair

namespace Table
variable (P : Frame)

def test (two : Bool) (X den : ℝ) :=
  let left := X * P.V * P.L * P.g^2 * P.h
  if two then left * P.d * P.M^2 - P.q^2 * bound P * deficit P * P.p * v P * den
  else left - P.d * P.q^3 * deficit P * P.p * den

theorem checked (two lower : Bool) :
    0 ≤ test P two (if lower then first P two else last P two)
      (if lower then den P else b P) := by
  have he := good two lower P.hp (sub_pos.mpr P.iY).le (P.low.trans P.αi).le
    (tp P).le (rp P).le (jp P).le
  have hd : P.h + (P.Y - P.i) = P.d := by unfold Frame.h Frame.d; ring
  have hg : P.d + P.i = P.g := by unfold Frame.d; ring
  have hb : t P + R P + j P = b P := by unfold t R j b Desk.b; ring
  have hu : P.h + t P = u P := by unfold Frame.h t u; ring
  have hU : P.h + b P = P.U := by unfold Frame.h Frame.U b Desk.b; ring
  have hL : u P + R P = P.L := by unfold u R Frame.L; ring
  have hp : P.g + t P = P.p := by unfold t; ring
  have hq : P.g + b P = P.q := Desk.bs P
  have hv : P.d + t P = v P := by unfold Frame.d v t; ring
  have hV : P.d + b P = P.V := by unfold Frame.d Frame.V b Desk.b; ring
  have hm : v P + R P = P.M := by unfold v R Frame.M; ring
  have hx : R P + j P = P.gap := by unfold R j Span.gap; ring
  simp only [raw,hd,hg,hb,hu,hU,hL,hp,hq,hv,hV,hm,hx,rem] at he
  exact he

end Table

end
end SPR.N9.HighBill
