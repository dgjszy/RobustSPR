import SPR.N9.SecondBill.Amounts

/-!
# Factors canceled before reading the area coefficients
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

theorem rewrite_tip (l : Bool) (F : ℝ) :
    reading P l F = u P * P.U * charge (t P) (b P) (K P true) (J P true) F (unit P l) := by
  have hu := wp P l
  have hp := P.pos
  have he : b P - unit P l = P.gap - P.gap * part P l / W P l := by
    rw [← length]
    linarith only [span P]
  rw [reading,charge,he,length,span,amount,sum]
  generalize F / unit P l = z
  field_simp

def H := space P + R P * P.gap
def Y (l : Bool) := P.p * v₀ P * (if l then V₀ P * t P else b P)
def Q (l : Bool) := if l then Y P l * space P * H P else Y P l
def factor (l : Bool) := if l then (1 : ℝ) else P.q * P.V

theorem hp : 0 < H P := add_pos (denom P) (mul_pos (rp P) P.pos)

theorem yp (he : Shift P) (l : Bool) : 0 < Y P l := by
  have he' := hE P
  have hs := sub_pos.mpr P.mp
  have ht := sub_pos.mpr (P.mp.trans P.lt)
  have hu := tp P
  have hb := Desk.bp P
  have ha := P.pp
  unfold Y
  rw [hv P he, hV P he]
  apply mul_pos (mul_pos ha (mul_pos hs he'))
  cases l
  · exact hb
  exact mul_pos (mul_pos ht he') hu

theorem qp (he : Shift P) (l : Bool) : 0 < Q P l := by
  cases l
  · exact yp P he false
  exact mul_pos (mul_pos (yp P he true) (denom P)) (hp P)

theorem scaled (he : Shift P) (l : Bool) (F : ℝ) :
    due P l F 1 * factor P l =
      Q P l * (P.q * P.V * v P) * bill P true F (unit P l) := by
  rw [due_eq P he l zero_lt_one,div_one,rewrite_tip]
  unfold bill
  cases l <;>
    simp only [base,den,side,Q,Y,H,W,point,factor,Bool.false_eq_true,if_false,if_true] <;> ring

end Ledger

end
end SPR.N9.SecondBill
