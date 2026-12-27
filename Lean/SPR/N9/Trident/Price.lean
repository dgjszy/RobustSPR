import SPR.N9.Trident.Comparison
import SPR.N9.Trident.Amplitude

/-!
# Necessary inequality with both costs
-/

namespace SPR.N9.Trident

noncomputable section

open Polynomial SPR.N8 SPR.N9.Spur
open SPR.N8.Five (Layout Form)
open SPR.N8.Twin (Pair quad)


namespace Upper

variable {B : Data} (A : Upper B)

variable {I : Interp B} {P : Project I} (R : Coordinates P)

theorem threshold :
    B.j + 2 * B.p - B.v < A.Λ := by
  unfold Λ total
  linarith only [A.jm,B.hj,B.sv,B.cpos,A.cb]

theorem actual (I : Interp B) {r : ℝ} (hr : B.x * B.v ≤ B.j * B.p * r) :
    -2 * B.L.m + 2 * (B.j + B.p - B.x - B.y) - (1 - I.ζ + I.ζ * r) * (B.γ * I.ω) <
      e B * (B.l - A.Λ) := by
  have hh := A.compare I
  have hi : A.ρ * B.r + A.ν < B.γ * I.ω * I.ζ * r := by
    apply lt_of_mul_lt_mul_right _ (mul_pos B.pj B.ppos).le
    linarith only [hh,mul_le_mul_of_nonneg_left hr (mul_pos (mul_pos B.gp I.wp) I.zp).le]
  rw [A.coefficients.1,A.coefficients.2,Spaced.top I] at hi
  unfold Λ total
  unfold sigma total at hi
  linarith only [hi,mul_nonneg B.dp.le (B.ew.coeff 3),B.rpos,B.τr,B.ac,B.τa,A.cb,A.jm]

/-- The second price d accounts for a possible quartic term in the even width. -/
theorem price {r d w : ℝ} (hr : B.x * B.v ≤ B.j * B.p * r)
    (he : e B * (B.l - A.Λ) ≤ B.γ * I.ω * I.ζ * d + w) (h₀ : 0 ≤ r + d) (h₁ : r + d ≤ 1) :
    -2 * B.L.m + 2 * (B.j + B.p - 2 * B.y)-
      (1 - I.ζ * (1 - (r + d))) * (3 * B.v - 2 * B.L.m + R.k + R.n - 2 * B.y) < w := by
  have hi : 0 ≤ 1 - I.ζ * (1 - (r + d)) := by
    linarith only [I.z1,mul_nonneg I.zp.le h₀]
  have hh := mul_nonneg (mul_nonneg I.zp.le (sub_nonneg.mpr h₁)) (sub_pos.mpr B.xy).le
  linarith only [A.actual I hr,he,mul_le_mul_of_nonneg_left (gross R) hi,hh,B.xy]

end Upper

end
end SPR.N9.Trident

