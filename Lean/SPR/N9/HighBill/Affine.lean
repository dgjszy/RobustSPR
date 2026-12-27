import SPR.N9.HighBill.Convert

/-!
# Both endpoint tests extend linearly to the original root
-/
namespace SPR.N9.HighBill
noncomputable section

open PairBridge RightEven SecPair

namespace Table
variable (P : Frame)

def high (two : Bool) := base P two / (P.U * P.q * P.V)
def early (two : Bool) := sec P two / (u P * P.p * side P two)

theorem side_pos (two : Bool) : 0 < side P two := by
  have h := vp P
  unfold side
  split <;> positivity

theorem endpoints (two : Bool) :
    price P two * den P ≤ u P * P.U * (s P * high P two + w P * early P two) ∧
    price P two * b P ≤ u P * P.U * early P two := by
  have a := up P
  have c := P.Up
  have d := P.Vp
  have e := P.pp
  have f := P.qp
  have l := side_pos P two
  constructor
  · refine (convert P two (checked P two true)).trans_eq ?_
    simp only [if_true,first,high,early]
    field_simp
  refine (convert P two (checked P two false)).trans_eq ?_
  simp only [Bool.false_eq_true,if_false,last,early]
  field_simp

theorem linear (two : Bool) (h : (P.q - P.N) * w P ≤ (P.N - P.p) * s P) :
    price P two * (Desk.a P * P.gap) ≤
    u P * P.U * ((P.q - P.N) * high P two + (P.N - P.p) * early P two) := by
  obtain ⟨ha,hb⟩ := endpoints P two
  have hc := mul_le_mul_of_nonneg_left ha (sub_pos.mpr P.Nq).le
  have hd := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr h)
  apply le_of_mul_le_mul_left _ (sign P)
  simp only [den,w,t,b,Desk.a,Desk.b,Span.gap] at hc hd ⊢
  linarith only [hc,hd]

end Table

end
end SPR.N9.HighBill
