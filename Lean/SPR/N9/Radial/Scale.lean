import SPR.N9.Radial.Read

/-!
# Remove the endpoint denominators in two stages
-/
namespace SPR.N9.Radial
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair
namespace Lane
variable (P : Frame)

theorem den_pos (he : Shift P) (l : Bool) : 0 < den P l := by
  have h := hE P
  have h₁ := P.pp
  have h₂ := P.qp
  have h₃ := sub_pos.mpr P.mp
  have h₄ := sub_pos.mpr (P.mp.trans P.lt)
  cases l <;> simp only [den,side,hv P he,hV P he,Bool.false_eq_true,if_false,if_true]
  all_goals positivity

def sum (l : Bool) := (W P l - part P l) * K P false + part P l * J P false
def amount (l : Bool) := u P * P.U * (W P l + P.gap * part P l * J P false)
def unit (l : Bool) := point P l / W P l

def reading (l : Bool) (F : ℝ) :=
  (amount P l + (F / unit P l - b P) * (u P * P.U * sum P l)) / W P l

theorem start_eq (he : Shift P) (l : Bool) :
    start P l = den P l * amount P l := by
  rw [start,amount,den,read_j P he]
  ring

theorem mix_eq (he : Shift P) (l : Bool) :
    mix P l = den P l * (u P * P.U * sum P l) := by
  cases l <;>
    simp only [mix,den,W,side,sum,part,read_k P he,read_j P he,
      Bool.false_eq_true,if_false,if_true] <;> ring

theorem due_eq (he : Shift P) (l : Bool) {A B : ℝ} (hb : 0 < B) :
    due P l A B = base P l * B * reading P l (A/B) := by
  have h₁ := mid P l
  have h₂ := wp P l
  rw [due,start_eq P he,mix_eq P he,base,reading,unit]
  field_simp

theorem measure (he : Shift P) (l : Bool) :
    P.q^2 - t P * P.q + P.h * (Table.floor P - t P * b P) / (2 * P.U)
      - Desk.e P * Desk.t P ≤ reading P l (Table.floor P) := by
  obtain ⟨A,B,hb,hf,hc⟩ := result P l
  have h₀ : 0 < base P l := mul_pos (mul_pos (wp P l) (den_pos P he l)) (mid P l)
  have h₁ := hE P
  have h₂ := P.Up
  have h₃ := P.Lp
  have h₄ := P.hp
  rw [certified,due_eq P he l hb,← exact_t,← show E P * Desk.e P = _ from he,cost] at hc
  rw [← hf]
  apply le_of_mul_le_mul_left _ (show 0 < base P l * B * 2 * P.U * (P.h * P.L * E P)
    by positivity)
  apply sub_nonneg.mp
  convert hc using 1
  field_simp
  ring

end Lane

end
end SPR.N9.Radial
