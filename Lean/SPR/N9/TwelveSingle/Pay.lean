import SPR.N9.TwelveSingle.Slope

/-!
# Pay for either sign of the centre by completing a square
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open Polynomial SPR.N8 SPR.N9.Twelve
variable (C : Chart)

variable {hs : C.row = 6} {L : Twin.Pair}

theorem pay_square (hu : C.Upper hs L) (hv : (C.capture hs L).Live) :
    C.earlyRatio * C.initialSlope L < C.earlyRatio * (1/(C.m-C.τ)) + 1/(C.h-C.τ) := by
  have hm := sub_pos.mpr C.τm'
  have hh := sub_pos.mpr C.τh'
  have hr := C.center_pos hu
  have ht : (C.τ-L.m)^2 ≤ L.val C.τ := hv.square C.τ
  have h₁ : C.initialSlope L ≤ 1/(C.m-C.τ)+(C.m-C.τ)/L.val C.τ := by
    unfold initialSlope
    field_simp
    linarith only [ht,sq_nonneg (C.τ-L.m-(C.m-C.τ))]
  have h₂ : C.earlyRatio*((C.m-C.τ)/L.val C.τ) < 1/(C.h-C.τ) := by
    field_simp
    linarith only [C.radius_cancel hu]
  linarith only [mul_le_mul_of_nonneg_left h₁ C.earlyPos.le,h₂]

theorem bill_lt (hu : C.Upper hs L) (hv : (C.capture hs L).Live) :
    C.earlyRatio*(2/(C.a-C.τ)+1/(C.b-C.τ)-1/(C.h-C.τ)) <
      1/(C.a-C.τ)+1/(C.h-C.τ) := by
  have he : 1/(C.s-C.τ) < 1/(C.b-C.τ) :=
    one_div_lt_one_div_of_lt (sub_pos.mpr C.τb) (sub_lt_sub_right (C.bc.trans (C.cw.trans C.ws)) _)
  have ht : 1/(C.l-C.τ) < 1/(C.m-C.τ) :=
    one_div_lt_one_div_of_lt (sub_pos.mpr C.τm') (sub_lt_sub_right (C.mp.trans C.pl) _)
  have hc : 1/(C.b-C.τ)-1/(C.h-C.τ)+1/(C.m-C.τ) ≤ C.charge := by
    unfold charge
    simp only [div_eq_mul_inv] at ht he ⊢
    linarith only [ht,he]
  linarith only [mul_le_mul_of_nonneg_left hc C.earlyPos.le,C.budget_slope hu,C.pay_square hu hv]

end
end SPR.N9.Pole44.Chart
