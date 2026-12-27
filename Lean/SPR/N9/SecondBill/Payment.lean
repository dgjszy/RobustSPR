import SPR.N9.SecondBill.HighBound
import SPR.N9.SecondBill.LowBound
import SPR.N9.SecondBill.Both

/-!
# The second comparison on the whole domain
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

theorem all_tests (l : Bool) (hf : Table.floor P ≤ Desk.area P) : tests P l (Desk.area P) := by
  have hd : P.h + D P = P.d := by unfold Frame.h D Frame.d; ring
  have hg : P.d + P.i = P.g := by unfold Frame.d; ring
  have ht : t P + R P + j P = b P := by unfold t R j b Desk.b; ring
  have ha : max ((P.h+D P+P.i)^3/(P.h+D P)) ((t P+R P+j P)^2) ≤ Desk.area P := by
    rw [hd,hg,ht]
    exact hf
  exact ⟨High.bound l (radius P) ha,Low.bound l (radius P) ha⟩

/-- Two arbitrary positive gaps, no normalization of d. -/
theorem second (he : Shift P) (hs : spaced P) (hf : Table.floor P ≤ Desk.area P) :
    Extra.Second P (Desk.upper P (Desk.area P)) (boost P) :=
  both_bounds P he hs hf (fun l => all_tests P l hf)

end Ledger

end
end SPR.N9.SecondBill
