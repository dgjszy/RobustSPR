import SPR.N8.Gain33.Standard
import SPR.N8.GainTables33.Cover

/-!
# The two span substitutions and their strictly positive denominators
-/

namespace SPR.N8.Gain33

noncomputable section

open GainTables33 Gram

namespace Scene.Valid

variable {B : Scene} (H : B.Valid)

include H

theorem z1 : B.z < 1 :=
  (lt_add_of_pos_right B.z H.dp).trans H.short

theorem D1 : B.D < 1 :=
  (lt_add_of_pos_left B.D H.zp).trans H.short

theorem span :
    ∃ w : ℝ, 0 ≤ w ∧ B.z * (1 - B.D) + B.C * w = (1 - B.D) * (1 + w) * B.E := by
  have hs := H.ds
  rw [s, div_lt_iff₀ (add_pos H.np H.mp)] at hs
  have ht : 0 < B.n * B.D - B.m * (1 - B.D) := by linarith only [hs]
  have hm := H.mp
  have hd := sub_pos.mpr H.D1
  let w := B.m * (1 - B.D) / (B.n * B.D - B.m * (1 - B.D))
  have he : w * (B.n * B.D - B.m * (1 - B.D)) = B.m * (1 - B.D) := div_mul_cancel₀ _ ht.ne'
  refine ⟨w, div_nonneg (mul_pos hm hd).le ht.le, ?_⟩
  unfold C E
  unfold n at he
  linarith only [he]

theorem full : ∃ w : ℝ, 0 ≤ w ∧ B.z + B.n * w = (1 + w) * B.E := by
  have hm := H.mp
  have hd := sub_pos.mpr H.m1
  refine ⟨B.m / (1 - B.m), by positivity, ?_⟩
  field_simp
  unfold E n
  ring

theorem shift_large (hd : 1 ≤ (B.n + 1) * B.D) :
    B.f * (B.z * B.n - 1) ^ 2 ≤
      B.C * B.f * (B.n + 1) ^ 2 * B.C - B.z * ((2 * B.n + 1) * B.δ * (B.n + 1) ^ 2) := by
  have hz := H.zp
  have hn := H.np
  have hf := H.fp
  have ht : 0 < 2 * B.z * B.f - B.z * (2 * B.n + 1) := by
    unfold f
    linarith only [mul_pos hz (add_pos (mul_pos (by norm_num : (0:ℝ)<2)
      (sq_pos_of_pos hn)) one_pos)]
  have h := add_pos (mul_pos (add_pos hn one_pos) (add_pos ht (mul_pos H.dp hf))) hf
  have hr := mul_nonneg (sub_nonneg.mpr hd) h.le
  unfold C δ f n at *
  linarith only [hr]

end Scene.Valid

end
end SPR.N8.Gain33
