import SPR.N8.Limits445.AtFirst

/-!
# A finite initial enclosure for the first-root ratio
-/

namespace SPR.N8.Limits445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (A : Physical.Valid B) (L : End B)

open Hermite445.Physical

include A

theorem pull :
    (arc B).slope B.P.a * (arc B).W B.P.a ≤ (arc B).D B.P.a * (arc B).grad B.P.a := by
  have hh := (readings B A).1
  let F := slope B A
  rw [hh.eq, (arc B).tangent hh F.left]
  linarith only [mul_nonneg (sq_nonneg ((arc B).D B.P.a)) F.lp]

theorem head :
    (B.G.a - B.G.z) * (B.ρ + B.G.z) * B.L.val B.P.a ≤
    B.G.z * B.G.a * (2 * B.L.val B.P.a + (B.ρ + B.G.z) * (B.R * (2 * B.P.a - 2 * B.L.m))) := by
  have hh := pull A
  have hx : B.P.a - B.P.τ = B.R * (B.ρ + B.G.z) := by rw [mul_add, B.ρeq, B.z]; ring
  have he : (arc B).slope B.P.a = B.R * (B.G.a - B.G.z) := by
    rw [mul_sub, B.a, B.z, Arc.slope, arc]
    dsimp only
    ring
  rw [he, Arc.W, Arc.D, Arc.grad, arc] at hh
  dsimp only at hh
  rw [hx, ← B.z, ← B.a] at hh
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos B.rp 3) (add_pos B.ρpos B.G.zp))
  linarith only [hh]

include H L

theorem near_ratio (hz : B.G.z ≤ 1 / 100) : B.ρ ≤ 2 * B.G.z := by
  have hl := first_pos H L hz
  have hh := head A
  have hp := mul_pos B.G.zp B.G.ap
  have hu := add_pos B.ρpos B.G.zp
  have hc := mul_le_mul_of_nonneg_left (log_bound H L hz) (mul_pos hp hu).le
  have ht : B.G.a - B.G.z ≥ 9 / 10 := by unfold Geometry.a; linarith only [hz]
  have hx := mul_le_mul_of_nonneg_right ht (mul_pos hu hl).le
  have hb := mul_lt_of_lt_one_right B.G.zp B.G.a1
  have hy := mul_le_mul_of_nonneg_right (hb.le.trans hz) (mul_pos hu hl).le
  apply le_of_mul_le_mul_right _ hl
  linarith only [hh, hc, hx, hy, mul_le_mul_of_nonneg_right hb.le hl.le, mul_pos B.G.zp hl]

theorem enclosure : B.profile.χ ≤ 200 := by
  change B.profile.r / B.G.z ≤ _
  rw [div_le_iff₀ B.G.zp]
  rcases le_or_gt B.G.z (1 / 100) with h|h
  · have hu := (near H).trans (near_ratio H A L h)
    norm_num [ε, Window445.count] at hu
    linarith only [hu, B.G.zp]
  · linarith only [distance H, h]

end
end SPR.N8.Limits445
