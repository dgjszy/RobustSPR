import SPR.N8.Panels.Interpret

/-!
# The omitted face on the chart below z = 1
-/

namespace SPR.N8.Panels

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue

private theorem contact (z : ℝ) (hz : 0 < z) :
    let D := 1 / (2 + z)
    let n := 1 + z
    let p := n ^ 2 + n + 1
    z * ((2 * n + 1) * (n + D)) ≤ (z + D) * p * (z + D) := by
  dsimp only
  field_simp
  linarith only [mul_nonneg (sq_nonneg (z ^ 2 + z - 1))
    (show 0 ≤ z ^ 2 + 3 * z + 3 by positivity)]

private theorem discount (z : ℝ) (hz : 0 < z) (hl : z ≤ 1) :
    let D := 1 / (2 + z)
    let n := 1 + z
    let p := n ^ 2 + n + 1
    (z + D) * p ≤ (2 * n + 1) * (n + D) := by
  dsimp only
  have hd : 1 / (2 + z) ≤ (1 : ℝ) / 2 := by gcongr; linarith
  have he : z * (1 + z) * (z + 1 / (2 + z)) ≤ 1 * (1 + 1) * (1 + 1 / 2 : ℝ) := by
    gcongr
  linarith only [he, hz]

private theorem second {d : Data ℝ} (hz : 0 < d.z) (hl : 0 < d.L) (hd : 0 < d.D)
    (hf : 0 < d.f) (hs : 0 < d.s) (hm : 0 < d.M) (hy : 0 < d.Y) (hu : 0 < d.U)
    (hx : 0 < d.X) (hb : d.M ≤ d.X * (d.z + d.L)) (ha : d.z * d.X ≤ d.M) :
    0 ≤ d.usual.J := by
  have hh : 0 < d.H := by unfold Data.H; positivity
  have hg : 0 ≤ d.G := mul_nonneg hf.le (mul_nonneg hz.le (sub_nonneg.mpr hb))
  have ht : 0 < d.T := add_pos_of_pos_of_nonneg (mul_pos hd hh) hg
  have hc : 0 < d.H * d.M - d.s * d.Y * d.b := by
    rw [show d.H * d.M - d.s * d.Y * d.b =
        (d.z + d.L) * (d.X * d.f * d.M + d.s * d.Y * (d.M - d.z * d.X)) by
      unfold Data.H Data.b
      ring]
    have := sub_nonneg.mpr ha
    positivity
  dsimp only [Data.usual]
  positivity

/-- Only the cleared polynomial is evaluated at t = 0. No pole or formula
with denominator t is used on the face. -/
theorem faceJ {z u w : ℝ} (hz : 0 < z) (hl : z ≤ 1) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    0 ≤ (formula .direct z (1 / (2 + z)) 0 u w).J := by
  let n := 1 + z
  let D := 1 / (2 + z)
  let B := n * (n + D) * (1 + 3 * u) + 3 * u ^ 2 * (n + D + z)
  have hp : 0 < n * (n + 2) * B := by unfold B D n; positivity
  have h₁ := mul_le_mul_of_nonneg_left (contact z hz) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (discount z hz hl) (mul_pos hp hz).le
  apply second (d := data .direct z D 0 u w)
  all_goals dsimp only [Data.L, Data.M, Data.Y, Data.n, data, D, add_zero]
  all_goals try positivity
  · unfold B D n at h₁
    linarith only [h₁]
  · unfold B D n at h₂
    linarith only [h₂]

end
end SPR.N8.Panels
