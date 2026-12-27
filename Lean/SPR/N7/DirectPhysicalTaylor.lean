import SPR.N7.DirectPhysicalWidthStationary

/-!
# The first two physical width coefficients in the flat chart

The missing quadratic coefficient gives stationarity at the actual
endpoint. The nonnegative linear coefficient bounds the remaining
curvature of the same joint residual there.
-/

namespace SPR.N7

open Polynomial

/-- The translated residual-width polynomial has exact ordinary
coefficients on the same affine denominator and residual. -/
theorem directResidual_taylor {A₁ A₂ A₃ T : ℝ} (hJ : directResidualJ A₂ A₃ T ≠ 0) :
    let B := directResidualJ A₂ A₃ T
    let G := directResidualG A₁ A₂ A₃ T
    let ρ := -A₃
    (directResidualWidthPolynomial A₁ A₂ A₃).comp (C T + X) =
      C (B ^ 2 * (1 - T * G - G ^ 2)) +
        C (B * ((T + G) * B - T - 2 * G - ρ * (2 + T * (T + G)))) * X +
        C (ρ ^ 2 + B - ρ * (T + (T + G) * B) - 1) * X ^ 2 - C ρ * X ^ 3 := by
  let B := directResidualJ A₂ A₃ T
  let G := directResidualG A₁ A₂ A₃ T
  let ρ := -A₃
  let J := C (1 + A₂) + C A₃ * X
  let U := X - C (A₁ + A₃)
  let τ := C T + X
  have hB : J.comp τ = C B - C ρ * X := by
    unfold J τ B ρ directResidualJ
    simp only [add_comp, mul_comp, C_comp, X_comp, map_add, map_mul, map_neg]
    ring
  have hcancel : T - (A₁ + A₃) = (T + G) * B := by
    unfold G directResidualG
    change T - (A₁ + A₃) = (T + (-T + (T - A₁ - A₃) / B)) * B
    have hBn : B ≠ 0 := hJ
    field_simp [hBn]
    ring
  have hU : U.comp τ = C ((T + G) * B) + X := by
    rw [← hcancel]
    simp only [U, τ, sub_comp, C_comp, X_comp, map_sub]
    ring
  have hshape : directResidualWidthPolynomial A₁ A₂ A₃ = J ^ 2 + X * U * J - U ^ 2 := by
    change J ^ 2 - X * (U - X * J) * J - (U - X * J) ^ 2 = _
    ring
  rw [hshape, sub_comp, add_comp, pow_comp, mul_comp, mul_comp, X_comp, pow_comp, hB, hU]
  change _ = C (B ^ 2 * (1 - T * G - G ^ 2)) + _ + _ - _
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one]
  ring

/-- On the true ordinary width, the coefficient of first order in the
flat endpoint variable vanishes and the second is nonnegative. -/
theorem directPhysical_taylor_coefficients {h r s d μ : ℝ} {W : ℝ[X]}
    (hr : 0 < r) (hrh : r < h) (hd : 0 < d) (hds : s ^ 2 < 4 * d) (hμ : 0 < μ)
    (hW : W = C μ * directResidualWidthShape (directPhysicalEndpoint h) (r⁻¹ - r) d s)
    (hn : W.natDegree ≤ 3) (h₁ : 0 ≤ W.coeff 1) (h₂ : W.coeff 2 = 0) (h₃ : 0 < W.coeff 3) :
    let T := directPhysicalEndpoint h
    let R := directPhysicalSymmetric h r s d
    let P := (directResidualWidthPolynomial R.1 R.2.1 R.2.2).comp (C T + X)
    P.coeff 1 = 0 ∧ 0 ≤ P.coeff 2 := by
  let T := directPhysicalEndpoint h
  let R := directPhysicalSymmetric h r s d
  let S := directPhysicalWidthScale h r s d μ
  have hS : 0 < S := by
    unfold S directPhysicalWidthScale
    exact div_pos (mul_pos hr (pow_pos (hr.trans hrh) 3))
      (mul_pos hμ (sq_pos_of_pos (directPhysical_product_scale_pos hr hrh hd hds)))
  have hP := directPhysical_width_polynomial hr hrh hd hds hμ hW hn h₂ h₃
  have hh : (C T - X).comp (C T + X) = -X := by simp
  have hP' :
      (directResidualWidthPolynomial R.1 R.2.1 R.2.2).comp (C T + X) =
        C (S * (W.coeff 3 * (T ^ 2 + 4) ^ 3)) +
          C (S * (W.coeff 1 * (T ^ 2 + 4))) * X ^ 2 -
          C (S * W.coeff 0) * X ^ 3 := by
    change directResidualWidthPolynomial R.1 R.2.1 R.2.2 =
      C S * directPhysicalCubic T (W.coeff 0) (W.coeff 1) (W.coeff 3) at hP
    rw [hP]
    unfold directPhysicalCubic
    simp only [mul_comp, add_comp, pow_comp, C_comp, hh, map_mul]
    ring
  dsimp only
  change _ ∧ 0 ≤ ((directResidualWidthPolynomial R.1 R.2.1 R.2.2).comp (C T + X)).coeff 2
  rw [hP']
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  norm_num
  exact mul_nonneg hS.le (mul_nonneg h₁ (by positivity))

end SPR.N7

namespace SPR.N7

open Polynomial

/-- The flat residual at the physical endpoint has the exact
symmetric-sum relations and the curvature bound from the ordinary width. -/
theorem directPhysical_endpoint_curvature {h r s d μ : ℝ} {W : ℝ[X]}
    (hr : 0 < r) (hrh : r < h) (hh₁ : h < 1) (hd : 0 < d) (hds : s ^ 2 < 4 * d)
    (hμ : 0 < μ) (hprod : r * d < h ^ 3)
    (hW : W = C μ * directResidualWidthShape (directPhysicalEndpoint h) (r⁻¹ - r) d s)
    (hn : W.natDegree ≤ 3) (h₁ : 0 ≤ W.coeff 1) (h₂ : W.coeff 2 = 0) (h₃ : 0 < W.coeff 3) :
    let T := directPhysicalEndpoint h
    let R := directPhysicalSymmetric h r s d
    let G := directResidualG R.1 R.2.1 R.2.2 T
    let ρ := -R.2.2
    R.1 = -2 * G - ρ * (1 + T ^ 2 + T * G) ∧
      R.2.1 = G / (T + G) + 2 * ρ * (T + 1 / (T + G)) ∧
      ρ * ((T + G) * (T + 2 * G) - 2) + ρ ^ 2 * (T + G) * (T * (T + G) + 1) ≤ G := by
  let T := directPhysicalEndpoint h
  let R := directPhysicalSymmetric h r s d
  let G := directResidualG R.1 R.2.1 R.2.2 T
  let B := directResidualJ R.2.1 R.2.2 T
  let ρ := -R.2.2
  have hh := hr.trans hrh
  have hT : 0 < T := by
    have hi := (one_lt_inv₀ hh).mpr hh₁
    unfold T directPhysicalEndpoint
    linarith only [hi, hh₁]
  obtain ⟨hρ, hB, hG⟩ := directPhysical_endpoint_reading hr hrh hd hds hprod
  change 0 < B at hB
  change 0 < G at hG
  have hTG := add_pos hT hG
  have hBval : B = 1 + R.2.1 - ρ * T := by unfold B directResidualJ ρ; ring
  have hGval : (T + G) * B = T - (R.1 + R.2.2) := by
    unfold G directResidualG
    change (T + (-T + (T - R.1 - R.2.2) / B)) * B = _
    field_simp [hB.ne']
    ring
  have he := directResidual_taylor (A₁ := R.1) hB.ne'
  have ⟨hzero, hlinear⟩ := directPhysical_taylor_coefficients hr hrh hd hds hμ hW hn h₁ h₂ h₃
  dsimp only at he hzero hlinear
  rw [he] at hzero hlinear
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X] at hzero hlinear
  norm_num at hzero hlinear
  have hlinear' : 0 ≤ ρ ^ 2 + B - ρ * (T + (T + G) * B) - 1 := by
    unfold ρ
    nlinarith only [hlinear]
  have hB' : (T + G) * B = T + 2 * G + ρ * (2 + T * (T + G)) := by
    have h := hzero.resolve_left hB.ne'
    change (T + G) * B - T - 2 * G + R.2.2 * (2 + T * (T + G)) = 0 at h
    unfold ρ
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · change R.1 = -2 * G - ρ * (1 + T ^ 2 + T * G)
    have hρ' : R.2.2 = -ρ := by unfold ρ; ring
    linear_combination hGval - hB' - hρ'
  · change R.2.1 = G / (T + G) + 2 * ρ * (T + 1 / (T + G))
    field_simp [hTG.ne']
    linear_combination hB' - (T + G) * hBval
  · change ρ * ((T + G) * (T + 2 * G) - 2) + ρ ^ 2 * (T + G) * (T * (T + G) + 1) ≤ G
    have hp := mul_nonneg hTG.le hlinear'
    have heq :
        (T + G) * (ρ ^ 2 + B - ρ * (T + (T + G) * B) - 1) =
          G - (ρ * ((T + G) * (T + 2 * G) - 2) +
            ρ ^ 2 * (T + G) * (T * (T + G) + 1)) := by
      linear_combination (1 - ρ * (T + G)) * hB'
    rw [heq] at hp
    exact sub_nonneg.mp hp

end SPR.N7
