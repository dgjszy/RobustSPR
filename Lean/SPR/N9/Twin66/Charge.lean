import SPR.N9.Twin66.Ordinary

/-!
# Cost of the actual quartic increment at the second contact
-/
namespace SPR.N9.Twin66
noncomputable section

namespace Gaps
variable {G : Gaps} (D : Coeffs G)

include D

theorem paid :
    D.c₂ + (3*G.V-G.d)*D.c₃ + (6*G.V^2-4*G.V*G.d+G.d^2)*G.B <
      G.R-G.X-G.Y+G.e := by
  rw [← coeff2 D,square]
  exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg G.ip (sub_neg.mpr (early D)))

theorem third_paid :
    3*G.V^2*G.B + 2*G.V*D.c₃ < G.R-G.X-G.Y+G.e := by
  have h := sub_pos.mpr G.dv
  have hd : 3*G.V^2 ≤ 6*G.V^2-4*G.V*G.d+G.d^2 := by
    linarith only [mul_pos h (show 0 < 3*G.V-G.d by linarith only [h,G.vp])]
  linarith only [paid D,mul_le_mul_of_nonneg_right hd G.Bp,
    mul_nonneg h.le D.h₃,D.h₂]

theorem floor : G.X+G.Y-G.e < G.R := by
  linarith only [third_paid D,mul_nonneg (sq_nonneg G.V) G.Bp,mul_nonneg G.vp.le D.h₃]

theorem yR : G.Y < G.R := by linarith only [floor D,ex D]

theorem gain : G.a + 3*G.V*G.B < 1 - G.R*(G.q-G.i) := by
  have h := coeff3 D
  unfold cubic at h
  linarith only [h,D.h₃,mul_nonneg (sub_nonneg.mpr G.dv.le) G.Bp,
    mul_lt_mul_of_pos_left (floor D) G.ip]

theorem a1 : G.a < 1 := by
  linarith only [gain D,mul_pos G.Rp (sub_pos.mpr G.iq),mul_nonneg G.vp.le G.Bp]

theorem Ro : G.R < G.ω := by
  rw [R]
  exact mul_lt_of_lt_one_left G.op₀ (a1 D)

omit D in
theorem Ra : G.R < G.a := mul_lt_of_lt_one_right G.ap G.op

theorem cover : G.Y+G.V < G.a*(G.ω+(1+G.q*G.ω)*G.V) := by
  have h := coeff3 D
  unfold cubic at h
  have hh : 0 < G.X+G.Y-G.e := by linarith only [ex D,G.yp]
  have hp : 0 ≤ (2*G.V-G.d)*(G.V-G.d)*G.B :=
    mul_nonneg (mul_nonneg (by linarith only [G.dv,G.vp]) (sub_nonneg.mpr G.dv.le)) G.Bp
  have h₁ : G.Y+G.V < G.R+(G.a+G.q*G.R)*G.V := by
    linarith only [hp,paid D,D.h₂,mul_nonneg (sub_nonneg.mpr G.dv.le) D.h₃,
      mul_nonneg G.vp.le D.h₃,ex D,mul_pos G.vp (mul_pos G.ip hh),
      congrArg (fun z => G.V*z) h]
  unfold R at h₁
  linarith only [h₁]

end Gaps

end
end SPR.N9.Twin66
