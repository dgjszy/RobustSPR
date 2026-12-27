import SPR.N9.SecondBill.Secants

/-!
# Second fee before normalization
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

def side (lower : Bool) := if lower then P.q * V₀ P * P.V else 1
def den (lower : Bool) := P.p * v₀ P * v P * side P lower
def mix (lower : Bool) :=
  if lower then u P * (space P - w P) * K₁ P * P.p * v₀ P * v P +
    P.U * w P * J₁ P * side P lower else P.U * J₁ P

def start (l : Bool) := u P * P.U * W P l * den P l +
  P.U * P.gap * part P l * J₁ P * side P l

def due (l : Bool) (A B : ℝ) :=
  start P l * point P l * B + (A * W P l - B * point P l * b P) * mix P l
def base (l : Bool) := W P l * den P l * point P l

def sum (l : Bool) := (W P l - part P l) * K P true + part P l * J P true
def amount (l : Bool) := u P * P.U * (W P l + P.gap * part P l * J P true)


def reading (l : Bool) (F : ℝ) :=
  (amount P l + (F / unit P l - b P) * (u P * P.U * sum P l)) / W P l

theorem start_eq (he : Shift P) (l : Bool) :
    start P l = den P l * amount P l := by
  rw [start,amount,den,secant P he]
  ring

theorem mix_eq (he : Shift P) (l : Bool) :
    mix P l = den P l * (u P * P.U * sum P l) := by
  cases l <;>
    simp only [mix,den,W,side,sum,part,slope P he,secant P he,
      Bool.false_eq_true,if_false,if_true] <;> ring

theorem due_eq (he : Shift P) (l : Bool) {A B : ℝ} (hb : 0 < B) :
    due P l A B = base P l * B * reading P l (A/B) := by
  have h₁ := mid P l
  have h₂ := wp P l
  rw [due,start_eq P he,mix_eq P he,base,reading,unit]
  field_simp

end Ledger

end
end SPR.N9.SecondBill
