import SPR.N9.TwoPrices.Marks

/-!
# Allocate the same excess to the two early poles and to the two late ones
-/
namespace SPR.N9.TwoPrices
noncomputable section

open Polynomial Interval SPR.N8 Fourth Middle Filter

open Relocate
namespace Band
variable (C : Layout)

abbrev eA := A₀ C-Z C
abbrev eR := A₀ C-left C.r C.v
abbrev eB := B₀ C-B C
abbrev eH := H₀ C-H C
abbrev eP := P C-P₀ C
abbrev eQ := Q C-Q₀ C
abbrev eL := right C.l C.v
abbrev debit := eA C/5 + eR C + eB C/2

theorem pos_a : 0 < eA C := sub_pos.mpr (Za C)
theorem pos_r : 0 < eR C := sub_pos.mpr (Ar C)
theorem pos_b : 0 < eB C := sub_pos.mpr (Bb C)
theorem pos_h : 0 < eH C := sub_pos.mpr (Hh C)
theorem pos_p : 0 < eP C := sub_pos.mpr (pP C)
theorem pos_q : 0 < eQ C := sub_pos.mpr (qQ C)
theorem pos_l : 0 < eL C := right_pos ((vq C).trans C.ql)

theorem paid : debit C + eH C + 2*eP C + 2*eQ C + eL C ≤ budget C := by
  have h := allowance C
  unfold debit eA eB eR eH eP eQ eL
  unfold spend at h
  linarith only [h]

theorem affording : debit C < budget C := by
  linarith only [paid C,pos_h C,pos_p C,pos_q C,pos_l C]

/-- Beyond the pole at b the weak pole has an extra reciprocal gain. -/
theorem bonus : B₀ C + (radius C-B C-budget C) < left C.s C.v := by
  have h := last C
  change left C.s C.v = 2*A₀ C-left C.r C.v+2*B₀ C+
    H₀ C-2*P₀ C+right C.l C.v-2*Q₀ C-W C at h
  unfold budget
  linarith only [h,Ar C,Za C,Bb C,Hh C,pP C,qQ C,pos_l C]

end Band

end
end SPR.N9.TwoPrices
