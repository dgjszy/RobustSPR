import SPR.N8.Limits445.Pitch
import SPR.N8.Limits445.Mass

/-!
# A fixed lower bound on the first odd coordinate
-/

namespace SPR.N8.Limits445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445


open Profile

variable (P : Profile)

theorem firstmass (hu : -5 ≤ P.U) (hz : P.G.z ≤ 1 / 100) :
    1 / 2 ≤ P.Q.f (-P.G.a) * P.V := by
  have hm : 9 / 10 ≤ P.G.a + (1 - P.G.a) * P.U := by
    unfold Geometry.a
    linarith only [mul_le_mul_of_nonneg_left hu P.G.zp.le, hz]
  rw [P.square]
  linarith only [pow_le_pow_left₀ (by norm_num) hm 2,
    mul_nonneg (sq_nonneg (1 - P.G.a)) (sub_nonneg.mpr P.variance)]

theorem firstprice (hu : -5 ≤ P.U) (hz : P.G.z ≤ 1 / 100) :
    1 / 2 ≤ P.g P.G.a := by
  rw [g, le_div_iff₀ P.np]
  linarith only [firstmass P hu hz, P.nM, P.M1]

theorem lowroof (hi : P.G.i ≤ 1 / 1000) (he : P.G.b * P.Q.e ≤ 4) : P.roof ≤ 29 := by
  have hv : P.G.V ≤ 2 := by
    rw [Geometry.V, div_le_iff₀ (mul_pos P.G.bp (sub_pos.mpr P.G.w1))]
    have hw : 2 * P.G.w ≤ 1 := by linarith only [hi, P.G.wi]
    linarith only [P.G.wb, mul_le_mul_of_nonneg_left hw P.G.bp.le]
  have hp : 0 ≤ P.G.ψ P.Q.σ := le_max_left _ _
  have hf := mul_le_mul (F2 P) (mψ P he) (mul_nonneg P.G.mp.le hp) (by norm_num)
  unfold roof
  linarith only [hv, hf, P.G.δ1]

theorem lowfee (ha : 9 / 10 ≤ P.G.a) : 1 / 2 ≤ feeA P.G ^ 2 * feeB P.G := by
  have h {x : ℝ} (hp : 0 < x) : 9 / 10 ≤ (1 + P.G.a * x) / (1 + x) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ha hp.le]
  exact le_trans (by norm_num : (1 : ℝ) / 2 ≤ (9 / 10) ^ 2 * (9 / 10))
    (mul_le_mul (pow_le_pow_left₀ (by norm_num) (h P.G.xp) 2) (h P.G.yp)
      (by norm_num) (sq_nonneg _))

theorem lowprice (hi : P.G.i ≤ 1 / 1000) (hr : P.r < 2) :
    200 ≤ (1 - P.G.i) / P.G.i * ((1 - P.G.b) / (P.G.s - P.G.b) * ((1 + P.χ) ^ 2 / P.χ)) := by
  have h₁ : 900 ≤ (1 - P.G.i) / P.G.i :=
    (le_div_iff₀ P.G.ip).mpr (by linarith only [hi])
  have h₂ : 1 / 4 ≤ (1 - P.G.b) / (P.G.s - P.G.b) := by
    rw [le_div_iff₀ (sub_pos.mpr P.G.bs)]
    unfold r at hr
    linarith only [hr, P.G.bi, hi]
  have h₃ : 1 ≤ (1 + P.χ) ^ 2 / P.χ :=
    (le_div_iff₀ P.χp).mpr (by linarith only [sq_nonneg P.χ, P.χp])
  exact le_trans (by norm_num : (200 : ℝ) ≤ 900 * (1 / 4 * 1))
    (mul_le_mul h₁ (mul_le_mul h₂ h₃ (by norm_num) (by linarith only [h₂]))
      (by norm_num) (by linarith only [h₁]))

end
end SPR.N8.Limits445
