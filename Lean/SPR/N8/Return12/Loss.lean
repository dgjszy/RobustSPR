import SPR.N8.Return12.First

/-!
# Eliminating h by a positive linear combination
-/

namespace SPR.N8.Return12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem saving : R.a < R.τ := by unfold a;linarith only [H.τ₁, H.τ₂]

theorem position_pos : R.D * (R.n - R.h) < (R.h - R.v) * R.z * R.T := by
  have h := H.position
  rw [Frame.K, div_mul_eq_mul_div, div_lt_iff₀ (mul_pos H.zp H.Tp)] at h
  rwa [mul_assoc (R.h - R.v)]

theorem eliminate_v :
    R.h * (R.n - R.v) * R.D < (R.h - R.v) * (R.n * R.D + R.v * R.z * R.T) := by
  linarith only [mul_lt_mul_of_pos_left H.position_pos H.vp]

theorem eliminate_x :
    R.h * R.z * (R.D - (1 - R.v) * R.T) < (R.h - 1) * (R.n * R.D + R.v * R.z * R.T) := by
  have he : R.n = R.z + 1 := by unfold Frame.z;ring
  have h := H.position_pos
  rw [he] at h ⊢
  linarith only [h]

theorem loss_negative {p : ℝ} (hw : R.P ≤ p) : R.loss p < 0 := by
  have hs := sub_pos.mpr H.s1
  have hf := sub_pos.mpr ((mul_lt_of_lt_one_left H.Tp H.vs).trans H.T1)
  have hg := add_pos (mul_pos H.np H.Dp) (mul_pos (mul_pos H.vp H.zp) H.Tp)
  have hu := div_pos (mul_pos H.Up H.np) H.zp
  have h₁ := mul_lt_mul_of_pos_left H.eliminate_v H.ap
  have h₂ := mul_lt_mul_of_pos_left H.eliminate_x (mul_pos hu hs)
  have h₃ := mul_lt_mul_of_pos_right H.amount hg
  have h₄ := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right H.saving
    (sub_pos.mpr H.vh)) hg
  have h₅ := mul_le_mul_of_nonneg_right hw (mul_pos (mul_pos H.hp hf) hg).le
  have he : R.U * R.n / R.z * R.z=R.U * R.n := div_mul_cancel₀ _ H.zp.ne'
  have h₆ := congrArg (fun x => x * (1 - R.s) * R.h * (R.D - (1 - R.v) * R.T)) he
  apply lt_of_mul_lt_mul_left _ H.hp.le
  unfold loss
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

end Valid

end
end SPR.N8.Return12
