import SPR.N9.SecondBill.Demand

/-!
# Undo the two endpoint cancellations
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

def both (l : Bool) := if l then (1 : ℝ) else space P * H P
def tail (l : Bool) := if l then (1 : ℝ) else H P
def delta (F : ℝ) := F * space P - t P * b P * H P
def gap := t P * P.U + P.h * j P
def residual (F : ℝ) := F * space P / H P - t P * b P
def ratio := t P * H P / space P

theorem both_pos (l : Bool) : 0 < both P l := by
  cases l
  · exact mul_pos (denom P) (hp P)
  exact zero_lt_one

theorem tail_pos (l : Bool) : 0 < tail P l := by
  cases l
  · exact hp P
  exact zero_lt_one

theorem gap_pos : 0 < gap P := add_pos (mul_pos (tp P) P.Up) (mul_pos P.hp (jp P))

theorem collapse (l : Bool) :
    Q P l * both P l = Y P l * space P * H P := by
  cases l <;> simp only [Q,both,Bool.false_eq_true,if_false,if_true] <;> ring

theorem short (l : Bool) :
    Q P l * tail P l = Y P l * W P l * H P := by
  cases l <;> simp only [Q,tail,W,Bool.false_eq_true,if_false,if_true] <;> ring

theorem diff (F : ℝ) : delta P F = residual P F * H P := by
  rw [residual,sub_mul,div_mul_cancel₀ _ (hp P).ne',delta]

theorem mass_eq (l : Bool) :
    mass P l * both P l =
    Y P l * space P * H P * bound P * P.V^2 * P.h * v P * P.L * E P * R₁ P := by
  rw [← collapse,mass]
  ring

theorem short_eq (l : Bool) :
    mass P l * tail P l =
    Y P l * W P l * H P * bound P * P.V^2 * P.h * v P * P.L * E P * R₁ P := by
  rw [← short,mass]
  ring

end Ledger

end
end SPR.N9.SecondBill
