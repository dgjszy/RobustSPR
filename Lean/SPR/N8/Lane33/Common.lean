import SPR.N8.Lane33.Threshold

/-!
# The common price at large first distance
-/

namespace SPR.N8.Lane33

noncomputable section

open Tables33 Gram

namespace Scene.Valid

variable {B : Scene} (H : B.Valid)

include H

theorem roomN : 0 < B.n ^ 2 - 1 := by
  linarith only [sq_nonneg (B.n - 1), H.n1]

theorem denom : B.f ≤ B.farDen := le_add_of_nonneg_right (mul_pos H.roomN H.mp).le
theorem denomPos : 0 < B.farDen := H.fp.trans_le H.denom

theorem lower : B.common ≤ B.minimum := by
  rw [minimum, common, H.eq_second]
  apply le_min
  · rw [first, div_le_iff₀ H.denomPos]
    exact mul_le_mul_of_nonneg_left H.denom H.np.le
  · rw [div_le_div_iff₀ H.denomPos H.bpos]
    have hp : 0 < (2 * B.n + 1) * B.m * (1 - B.m) := by
      have := H.np
      have := H.mp
      have := sub_pos.mpr H.m1
      positivity
    unfold a b farDen f
    linarith only [hp]

theorem excess (hz : 7 / 4 ≤ B.z) : 1 < B.z * B.f / (B.n * (2 * B.n + 1)) := by
  have hn := H.np
  rw [one_lt_div (by positivity)]
  have h : 0 ≤ B.z - 7 / 4 := sub_nonneg.mpr hz
  unfold f n
  linarith only [h, sq_nonneg (B.z - 7 / 4), pow_nonneg h 3]

theorem roomFar (hz : 7 / 4 ≤ B.z) : B.z * B.δ < B.C * B.common * (B.z + B.L) := by
  have h₁ : B.farDen < B.n * (2 * B.n + 1) := by
    have h := mul_lt_of_lt_one_right H.roomN H.m1
    unfold farDen f
    linarith only [h]
  have h₂ : B.z < B.z ^ 2 * B.f / B.farDen := by
    have h := H.excess hz
    have hn := H.np
    rw [one_lt_div (by positivity)] at h
    rw [lt_div_iff₀ H.denomPos]
    linarith only [mul_lt_mul_of_pos_left (h₁.trans h) H.zp]
  have h₃ : B.z < B.z * B.common * B.z / B.n := by
    rw [common]
    apply h₂.trans_eq
    have hn := H.np
    have hd := H.denomPos
    field_simp
  have h₄ : B.z * B.δ < B.C * B.n := by
    unfold C δ n
    linarith only [H.dp]
  have h₅ : B.C < B.z + B.L := by unfold C L; linarith only [H.tp]
  have h₆ : B.n < B.common * B.z := by
    rw [lt_div_iff₀ H.np] at h₃
    apply lt_of_mul_lt_mul_left _ H.zp.le
    rwa [← mul_assoc]
  have h₇ := H.dp
  have h₈ : B.z < B.C := lt_add_of_pos_right _ h₇
  have hp : 0 < B.common := div_pos (mul_pos H.np H.fp) H.denomPos
  apply h₄.trans
  rw [mul_assoc]
  exact mul_lt_mul_of_pos_left
    (h₆.trans (mul_lt_mul_of_pos_left (h₈.trans h₅) hp)) H.cp

end Scene.Valid

end
end SPR.N8.Lane33
