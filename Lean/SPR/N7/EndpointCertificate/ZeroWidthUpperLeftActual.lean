import SPR.N7.EndpointCertificate.ZeroWidthUpperLeftVerified
import SPR.N7.EndpointCertificate.DyadicPackedLeaf

/-!
# Excluding the actual upper-left affine sign

The exact integer mask certifies every control of the same ordinary
chart polynomial. The relative midpoint proves strictness in the
correct position, including the closed chart seams.
-/

namespace SPR.N7.EndpointCertificate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 10000 in
-- This is the direct exact integer test, using the same trimmed terms as the net.
/-- The exact mask of the selected upper-left comparison. -/
theorem upperLeftAffineComparison_mask :
    (dyadicHomogeneous DyadicCube.unit (18, 12, 2) upperLeftAffineComparison.trim.terms).signCheck
      96 (powerCode (18, 12, 2) + 1) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
-- The exact numerical facts used here are the fixed chart's bounds and mask.
/-- No physical point in this upper-left chart has the affine constant sign. -/
theorem zeroWidth_upperLeft_affine_impossible {p : CubePoint} (hp : InCube p)
    (hphys : ZeroPriceChart.upperLeft.first p.1 p.2.1 ∈ Set.Ioo 0 1 ∧
      ZeroPriceChart.upperLeft.second p.1 p.2.1 ∈ Set.Ioo 0 1 ∧ p.2.2 ∈ Set.Ioo 0 1)
    (hJ : 0 ≤ zeroPriceCubeJ.eval (ZeroPriceChart.upperLeft.first p.1 p.2.1)
      (ZeroPriceChart.upperLeft.second p.1 p.2.1) p.2.2) : False := by
  let P := upperLeftAffineComparison
  let deg : Index := (18, 12, 2)
  have hd : degreesFit P deg.1 deg.2.1 deg.2.2 = true := by decide +kernel
  have hZ : integerPowerBasis P = true := by decide +kernel
  have hmass : (dyadicHomogeneous DyadicCube.unit deg P.trim.terms).budget +
      ((2 ^ (96 - 1) - 1 : ℕ) : ℤ) < powerSignBase 96 := by decide +kernel
  have hctrl := dyadicPacked_nonpos DyadicCube.unit P hd hZ (by decide : deg.1 < 64 ∧ deg.2.1 < 64)
    (by decide : (1 : ℕ) < 2 ^ 96) hmass upperLeftAffineComparison_mask
  obtain ⟨f₁, hf₁⟩ := FaceCoordinate.exists_match (hp .first)
  obtain ⟨f₂, hf₂⟩ := FaceCoordinate.exists_match (hp .second)
  obtain ⟨f₃, hf₃⟩ := FaceCoordinate.exists_match (hp .third)
  let f : CubeFace := (f₁, f₂, f₃)
  have hface : ZeroPriceChart.upperLeft.openFaces f = true :=
    (ZeroPriceChart.openFaces_iff .upperLeft (hp .first) (hp .second) (hp .third) hf₁ hf₂ hf₃).mpr hphys
  have hwitness := dyadicSample_supported_neg DyadicCube.unit P hd hZ (upperLeft_midpoints f hface)
  have hN := DyadicCube.unit.strictlyNegativeOnFace P hd hZ hctrl
    (hp .first) (hp .second) (hp .third) hf₁ hf₂ hf₃ hwitness
  change P.eval (DyadicCube.unit.affine.point p).1 (DyadicCube.unit.affine.point p).2.1
    (DyadicCube.unit.affine.point p).2.2 < 0 at hN
  rw [DyadicCube.unit_affine, AffineCube.unit_point] at hN
  change upperLeftAffineComparison.eval p.1 p.2.1 p.2.2 < 0 at hN
  rw [upperLeftAffineComparison_eval] at hN
  exact not_lt_of_ge (mul_nonneg (by positivity) hJ) hN

end SPR.N7.EndpointCertificate
