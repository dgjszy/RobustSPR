import SPR.N8.Tail33.Odd

/-!
# Displacement bound at the lower odd terminal root
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem atN :
    R.n / (R.n - R.k) - R.k / (R.n + 2 * R.k) < R.N * R.b R.n / (R.n - R.k) := by
  have hn := H.np
  have hk := H.kp
  have ho := H.op
  have hnk := sub_pos.mpr H.kn
  have h₁ : R.o / (R.n + R.o) < R.k / (R.n + 2 * R.k) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [H.small]
  have h₂ : R.n - R.o / (R.n + R.o) * (R.n - R.k) < R.N * R.b R.n := by
    apply lt_of_lt_of_le _ (H.bmin hn)
    field_simp
    linarith only [H.budget]
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right h₂.le hnk.le)
  rw [sub_div, mul_div_cancel_right₀ _ hnk.ne']
  exact sub_lt_sub_left h₁ _

theorem atN_unit :
    (R.n ^ 2 + R.n + 1) / (R.z * (R.n + 2)) < R.N * R.b R.n / (R.n - R.k) := by
  have hn := H.np
  have hk := H.kp
  have hz := H.zp
  have hnk := sub_pos.mpr H.kn
  have h : R.z * (R.n - R.k) < (R.n + 2) * (R.n + 2 * R.k) := by
    unfold Frame.z
    gcongr <;> linarith [H.n1]
  have h₁ := mul_pos (mul_pos hn (sub_pos.mpr H.k1)) (sub_pos.mpr h)
  apply lt_trans _ H.atN
  have hz' := sub_pos.mpr H.n1
  unfold Frame.z at h₁ ⊢
  field_simp
  linarith only [h₁]

end Valid

end
end SPR.N8.Tail33
