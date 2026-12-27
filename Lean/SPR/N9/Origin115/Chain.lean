import SPR.N9.Origin115.Fourth

/-!
# All four readings on the same early interval
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial Bands Ratio Shift SPR.N8 SPR.N9.Twelve
variable (C : Chart)

theorem fourth_low (hs : C.row = 6) (L : Twin.Pair) :
    C.probe*C.oddFactor < (C.capture hs L).cash C.w := by
  let D := C.capture hs L
  have hp : 0 < D.cash C.w := D.cash_pos (C.ws.trans C.sd)
  have hr := mul_lt_mul_of_pos_left C.late_charge_w hp
  rw [← mul_assoc,← C.fourth_eq] at hr
  apply lt_of_mul_lt_mul_right _ C.late_pos.le
  convert hr using 1
  ac_rfl

def lower (hs : C.row = 6) (L : Twin.Pair) :=
  let D := C.capture hs L
  (1+(C.w-C.b)*D.rateSum C.b C.w)*(C.probe*C.oddFactor)

theorem both_pay (hs : C.row = 6) :
    ∃ L, let D := C.capture hs L
    D.Live ∧ C.lower hs L < D.entry ∧ D.earlyCost < D.startBound ∧
    D.loads C.τ + D.penalty C.τ/2 < C.c-C.τ := by
  obtain ⟨L,h,hp⟩ := C.single_origins hs
  let D := C.capture hs L
  refine ⟨L,h,?_,hp.price,h.root_cap C.τp.le C.τr⟩
  have hw := C.bc.trans C.cw
  have hd := C.ws.trans C.sd
  have hc : 0 < 1+(C.w-C.b)*D.rateSum C.b C.w :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sub_pos.mpr hw).le
      (D.rent_bill hw hd).amount)
  exact (mul_lt_mul_of_pos_left (C.fourth_low hs L) hc).trans_le
    ((D.cash_step hw hd).trans_eq hp.fee.symm)

end
end SPR.N9.Pole44.Chart
