import SPR.N9.Radial.Ceiling

/-!
# The second pair of secant prices
-/
namespace SPR.N9.SecondBill
noncomputable section

open PairBridge HighBill HighBill.Table RightEven SecPair Radial Radial.Lane
namespace Ledger
variable (P : Frame)

def J₁ := v P * j₀ P + P.U * P.q * V₀ P
def K₁ := P.V * k₀ P + P.U * P.q * V₀ P

theorem secant (he : Shift P) :
    J₁ P = u P * P.p * v₀ P * v P * J P true := by
  have h := up P
  have a := P.pp
  have s := sub_pos.mpr P.mp
  have hv' := vp P
  have hh : 1 + P.gap * P.j₀ = P.q * (P.q-P.m) / (P.p * (P.p-P.m)) := by
    unfold Frame.j₀ Span.gap
    field_simp
    ring
  simp only [J₁,read_j P he,J,Table.start,Bool.false_eq_true,if_false,if_true,
    Frame.j₁,hh,hv P he,hV P he]
  unfold v at *
  field_simp
  ring

theorem slope (he : Shift P) :
    K₁ P = P.U * P.q * V₀ P * P.V * K P true := by
  have h := P.Vp
  have hu := P.Up
  simp only [K₁,read_k P he,K,rate,Bool.false_eq_true,if_false,if_true,Frame.k₁]
  field_simp
  ring

end Ledger

end
end SPR.N9.SecondBill
