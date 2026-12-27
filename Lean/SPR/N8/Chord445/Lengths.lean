import SPR.N8.Chord445.Cross

/-!
# Cancel the common length unit in the chord estimate
-/

namespace SPR.N8.Chord445

noncomputable section

open Scale44 Shared44 Projection445 Lower445 Window445 Hermite445

variable {B : Reading} (H : Origin B count) (L : End B)

theorem far {C : Reading} {e v : ℝ} (he : e * (v - C.P.s) = C.R) (hp : 0 < e) :
    (v - C.P.r) * (1 - 1 / (1 + e)) = C.R := by
  rw [← sub_add_sub_cancel v C.P.s C.P.r, show C.P.s - C.P.r = C.R from rfl]
  field_simp
  linarith only [he]

theorem left (C : Reading) :
    (C.P.x - C.P.a) * (1 - C.profile.κ) = C.R * (C.G.a + C.G.z * C.profile.κ) := by
  have hx : (C.P.x - C.P.r) * (1 - C.profile.κ) = C.R := far C.x C.G.xp
  rw [mul_add, ← mul_assoc, C.a, C.z]
  unfold Units.R at hx
  linarith only [hx]

theorem late_l (C : Reading) : (C.P.l - C.P.r) * (1 - C.profile.M) = C.R :=
  far C.l C.G.lp

theorem late_j (C : Reading) : (C.P.j - C.P.r) * (1 - C.profile.n) = C.R :=
  far C.j C.G.jp

theorem ratio_a (C : Reading) : C.P.a - C.P.τ ≤ (C.P.a - C.P.r) * (1 + C.profile.χ) := by
  have hh : C.G.z * C.profile.χ = C.profile.r := mul_div_cancel₀ _ C.G.zp.ne'
  rw [← C.z, mul_assoc, mul_add, mul_one, hh, mul_add, C.z, C.root]
  linarith only [C.P.tp]

include H

theorem ratio_w : B.R * (1 - B.G.w + ε * B.profile.r) ≤ B.P.w - B.P.τ := by
  have h := mul_le_mul_of_nonneg_left (near H) B.rp.le
  rw [B.ρeq] at h
  rw [mul_add, mul_sub, mul_one, B.w]
  unfold Units.R at *
  linarith only [h]

end
end SPR.N8.Chord445
