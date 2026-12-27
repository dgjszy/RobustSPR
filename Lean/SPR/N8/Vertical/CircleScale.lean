import SPR.N8.Vertical.Gain

/-!
# Normalizing the sum and product of the two middle roots
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt product_less)
open Projection

namespace Full

variable (F : Full)

def q := F.k/F.w
def θ := F.a*F.η
def A₀ := (1+(6*F.q)^2)*(1+(6*F.θ*F.q)^2)
def C₀ := 6+2*F.z+2*F.q*(1+F.θ)

theorem qp : 0 < F.q := div_pos F.kp F.wp
theorem θp : 0 < F.θ := mul_pos F.ap F.ep

theorem link : F.extent ≤ F.w * (2 + F.z + F.q * (1 + F.θ)) + F.f := by
  have ht : F.w*F.q = F.k := mul_div_cancel₀ _ F.wp.ne'
  rw [Data.extent,← F.center,θ]
  linarith only [F.sw,F.hw,congrArg (fun x => x*(1+F.a*F.η)) ht]

theorem extent_bound : 2 * F.extent ≤ F.f * F.C₀ := by
  have hq := F.qp
  have hz := F.zp
  have ho := F.θp
  unfold C₀
  linarith only [F.link,mul_le_mul_of_nonneg_right F.wf.le
    (show 0 ≤ 2+F.z+F.q*(1+F.θ) by positivity)]

theorem roots :
    let b := F.w/6
    (b ^ 2 + (F.u * F.k) ^ 2) * (b ^ 2 + (F.v * F.k) ^ 2) ≤ b ^ 4 * F.A₀ := by
  have he : F.u^2+F.v^2 ≤ 1+F.θ^2 := by
    rw [θ,F.center]
    linarith only [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (n := 2) F.up.le F.ut.le))
      (sub_nonneg.mpr (pow_le_one₀ (n := 2) F.vp.le F.vt.le))]
  intro b
  calc
    _ ≤ (b^2+F.k^2)*(b^2+(F.θ*F.k)^2) := by
      have hh : F.θ = F.u*F.v := F.center
      rw [hh] at he ⊢
      linarith only [mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg b) (sq_nonneg F.k))]
    _ = _ := by
      have := F.wp
      unfold A₀ q b
      field_simp

end Full

end
end SPR.N8.Vertical
