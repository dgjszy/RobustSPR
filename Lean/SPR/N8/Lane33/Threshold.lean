import SPR.N8.Lane33.Minimum

/-!
# The endpoint price before and after z + s=1
-/

namespace SPR.N8.Lane33

noncomputable section

open Tables33 Gram

namespace Scene.Valid

variable {B : Scene} (H : B.Valid)

include H

theorem boundary (he : 1 ≤ B.z + B.s) :
    B.z * (1 + (B.z + B.s)) ≤ (B.z + B.s) ^ 2 * B.minimum := by
  let e := B.z + B.s - 1
  have ep : 0 ≤ e := sub_nonneg.mpr he
  have hp : 0 < 1 + B.s * e := add_pos_of_pos_of_nonneg one_pos (mul_nonneg H.sp.le ep)
  have hr : 0 < 1 - 3 * B.s + B.s ^ 2 := by
    linarith only [H.s2, mul_le_mul_of_nonneg_left he H.sp.le]
  have h₁ : 0 ≤ e * (1 - 3 * B.s + B.s ^ 2) + (1 - 2 * B.s) * e ^ 2 :=
    add_nonneg (mul_nonneg ep hr.le) (mul_nonneg (by linarith only [H.half]) (sq_nonneg _))
  rw [H.smaller he, H.ratio, ← mul_div_assoc, le_div_iff₀ hp]
  have h₂ := mul_nonneg (add_pos_of_pos_of_nonneg (show 0 < (2 : ℝ) by norm_num) ep).le h₁
  unfold n
  unfold e at h₂
  linarith only [h₂]

theorem cost : B.z * B.δ ≤ B.C ^ 2 * B.minimum := by
  have δ : B.δ = 1 + B.C := by unfold Scene.δ n C; ring
  rw [δ]
  rcases le_total (B.z + B.s) 1 with h|h
  · have h₁ : 1 + B.C ≤ 2 * B.C ^ 2 := by
      linarith only [H.long, sq_nonneg (B.C - 1)]
    exact (mul_le_mul_of_nonneg_left h₁ H.zp.le).trans
      (by linarith only [mul_le_mul_of_nonneg_left (H.before h) (sq_nonneg B.C)])
  · have h₁ : B.z + B.s < B.C := add_lt_add_right H.ds _
    have e : (B.z + B.s) ^ 2 * (1 + B.C) ≤ B.C ^ 2 * (1 + (B.z + B.s)) := by
      have q := add_pos H.zp H.sp
      linarith only [mul_nonneg (sub_nonneg.mpr h₁.le)
        (add_pos (add_pos H.cp q) (mul_pos H.cp q)).le]
    apply le_of_mul_le_mul_right _ (add_pos one_pos (add_pos H.zp H.sp))
    linarith only [mul_le_mul_of_nonneg_right e H.minPos.le,
      mul_le_mul_of_nonneg_right (H.boundary h) (add_pos one_pos H.cp).le]

theorem room : B.z * B.δ < B.C * B.minimum * (B.z + B.L) := by
  have h := mul_pos (mul_pos H.cp H.minPos) H.tp
  have e : B.z + B.L = B.C + B.t := by unfold C L; ring
  rw [e]
  linarith only [H.cost, h]

end Scene.Valid

end
end SPR.N8.Lane33
