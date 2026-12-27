import SPR.N9.Floor.Charge
import SPR.N9.Floor.Prices
import SPR.N9.Floor.SecondShift

/-!
# Simultaneous transport of all five constraints
-/
namespace SPR.N9.Floor.Source
noncomputable section
variable (S : Source)

theorem bound_third :
    (S.Y S.U - S.Y S.H)^2 * (S.Y S.E - S.Y S.U) *
        (S.Y S.X + 1 - S.Y S.X / S.Y S.E) <
      (S.Y S.C - S.Y S.U) * (S.Y S.U - 1 + (1 - S.Y S.H)^2) * S.Y S.U * S.Y S.E := by
  have h : S.Y S.U - S.Y S.D < S.Y S.U - 1 + (1 - S.Y S.H)^2 := by
    have h₁ := S.lowD
    unfold low at h₁
    linarith only [h₁]
  rw [← div_lt_iff₀ (S.pos (S.z1.trans S.E1)),mul_div_assoc]
  refine lt_trans (mul_lt_mul_of_pos_left S.cheaper (mul_pos
    (pow_pos (sub_pos.mpr (S.inc (S.h1.trans S.U1))) 2) (sub_pos.mpr (S.inc S.UE)))) ?_
  refine lt_trans ?_ (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left h (sub_pos.mpr (S.inc S.UC))) (S.pos (S.z1.trans S.U1)))
  have hs := S.sp
  rw [S.diff,S.diff,S.diff,S.diff,Y]
  field_simp
  exact S.third_short

include S in
/-- The strict inequalities are incompatible even before changing coordinates. -/
theorem impossible : False :=
  Data.impossible ⟨S.Y S.H,S.Y S.X,S.Y S.U,S.Y S.C,S.Y S.b,S.Y S.E,S.pos S.zh,
    S.yh.trans S.h1,S.X1.trans (S.ys S.X1),S.inc S.XU,S.inc S.UC,S.inc S.Cb,
    S.inc S.bE,S.bound_inv,S.bound_price,S.bound_third,S.bound_second⟩

end
end SPR.N9.Floor.Source
