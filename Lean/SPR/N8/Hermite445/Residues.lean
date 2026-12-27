import SPR.N8.Hermite445.Physical

/-!
# Two lower bounds for the value of the quadratic at s
-/

namespace SPR.N8.Hermite445

noncomputable section

open Polynomial

open Filter Topology Scale44 Shared44 Lower445

namespace Physical

variable (B : Reading)

theorem lower (H : Valid B) : (B.P.s-B.P.a)^2*(B.P.s-B.P.b)^2 ≤
    (B.P.s-B.P.τ)^2*B.L.val B.P.s := by
  let F := slope B H
  have hx := ((arc B).roots F B.P.ab (readings B H).1 (readings B H).2).1
  have hh : 1 ≤ 1+F.p+(B.P.b-B.P.r)*F.u := le_trans (le_add_of_nonneg_right F.pp)
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (B.P.ra.trans B.P.ab).le) F.up))
  exact le_trans (le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hh) hx.ge

theorem boundC (H : Valid B) : (B.G.a*B.G.b*B.G.Δ)^2 * B.Q.C ≤ 1 := by
  have he : B.R^4 * (B.G.a*B.G.b*B.G.Δ)^2 ≤ B.R^2 * B.L.val B.P.s := by
    have hh := mul_le_mul_of_nonneg_right (lower B H) (sq_nonneg B.G.Δ)
    rw [mul_right_comm ((B.P.s-B.P.τ)^2), ← mul_pow (B.P.s-B.P.τ),mul_comm (B.P.s-B.P.τ),B.δ,
      ← B.a, ← B.b] at hh
    linarith only [hh]
  change _ * (B.R^2/B.L.val B.P.s) ≤ 1
  rw [← mul_div_assoc, div_le_one B.pos]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos B.rp)
  linarith only [he]

theorem normalized (H : Valid B) :
    (B.G.a*B.G.b*B.G.Δ)^2 * B.profile.σ ≤ B.profile.V := by
  change _ * (B.Q.C*B.profile.V) ≤ _
  rw [← mul_assoc]
  exact mul_le_of_le_one_left B.profile.Vp.le (boundC B H)

/-- The lower value at s also bounds the positive slope from above. -/
theorem slope_bound (H : Valid B) : B.G.a*B.G.b*B.G.Δ * B.Q.e ≤ 1 := by
  have hh := mul_le_mul_of_nonneg_left B.disc (sq_nonneg (B.G.a*B.G.b*B.G.Δ))
  have ht := hh.trans (boundC B H)
  rw [← mul_pow] at ht
  nlinarith only [ht,sq_nonneg (B.G.a*B.G.b*B.G.Δ*B.Q.e-1)]

end Physical

end
end SPR.N8.Hermite445
