import SPR.N9.Middle.Normalize

/-!
# Recover the cleared angular term without an assumption on its sign
-/
namespace SPR.N9.Plane.Data
noncomputable section

open Middle
variable (P : Data)

theorem mBM1 : P.mB * P.mM < 1 := (mul_lt_of_lt_one_right P.mBp P.mM1).trans P.mB1

theorem Ridge.mMR1 {P : Data} (g : P.Ridge) : P.mM * P.mR < 1 :=
  (mul_lt_of_lt_one_right P.mMp g.mR1).trans P.mM1

theorem Ridge.mA_eq {P : Data} (g : P.Ridge) :
    P.mA * (1 - P.mB * P.mM) * (1 - P.mM * P.mR) ^ 2 =
      P.mM * (P.mR ^ 2 * (1 - P.mM) * (1 - P.mB * P.mM) - (1 - P.mR) ^ 2) := by
  have ht : P.h * P.s * Real.sqrt P.μ = P.mM * P.mR := by
    rw [mM,← P.mRq]
    linear_combination P.h * P.mR * Real.sq_sqrt P.mp.le
  have he : (Real.sqrt P.μ - P.s) ^ 2 = P.μ * (1 - P.mR) ^ 2 := by
    rw [← P.mRq,← one_sub_mul, mul_pow,Real.sq_sqrt P.mp.le,mul_comm]
  have hh := pow_pos (sub_pos.mpr g.mMR1) 2
  have hb := sub_pos.mpr P.mBM1
  rw [mA,proj,Projection.curve,ht,Real.sq_sqrt P.mp.le,he,← P.mBM,P.ss]
  rw [mul_right_comm _ (1 - P.mB * P.mM),mul_assoc P.h,div_mul_cancel₀ _ hh.ne',
    mul_assoc P.h,sub_mul,div_mul_cancel₀ _ hb.ne']
  unfold mM
  have hy := P.mY
  unfold mM at hy
  linear_combination -(1 - P.h * P.μ) * (1 - P.mB * (P.h * P.μ)) * hy

theorem Ridge.angle_neg {P : Data} (g : P.Ridge) {R F Z C : ℝ}
    (h : P.Span R) (hz : P.mZ R ≤ P.quietZ P.Y)
    (hf : 0 < F) (he : Z = P.mz R * F) (hc : C = P.mc R * F) :
    Middle.angle P.mB P.mU P.mM P.mR F Z C < 0 := by
  have hh := pow_pos (sub_pos.mpr g.mMR1) 2
  have hb := sub_pos.mpr P.mBM1
  norm_num only [Middle.angle,Cross.Cone.N,Nat.cast_one]
  rw [he,hc,← g.mA_eq]
  have hu := mul_lt_mul_of_pos_right (g.mAngle h hz)
    (mul_pos (mul_pos hb hh) (pow_pos hf 2))
  linarith only [hu]

end
end SPR.N9.Plane.Data
