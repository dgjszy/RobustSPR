import SPR.N8.Head11Gain.Tests

/-!
# Retaining both possible signs of one minus twice the rate
-/

namespace SPR.N8.Head11Gain

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem at_root (h : 1 < R.π) (hl : 271 / 500 ≤ Real.sqrt R.z) :
    (R.c ^ 2 - R.c * R.z - R.z ^ 2) * (1 - R.z) ≥ (R.c - R.z) * (1 - 2 * R.z) ∧
    2 * (R.c ^ 2 - R.c * R.z - R.z ^ 2) * (1 - R.z) ≥ R.c * (1 - 2 * R.z) := by
  have hs := H.root_gap h
  have he := Real.sq_sqrt H.zp.le
  have hr : Real.sqrt R.z ≤ 355 / 500 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith only [H.z2]⟩
  have ht := test_0 hl hr
  have hu := test_1 hl hr
  simp only [test, Bool.false_eq_true, if_false, if_true, show Real.sqrt R.z ^ 4 = R.z ^ 2 by
    rw [show 4=2 * 2 from rfl, pow_mul, he], he] at ht hu
  have h₀ : 1 < R.c + (1 + Real.sqrt R.z) / 2 - R.z := by linarith only [hl, hs, H.z2]
  have h₁ : 0 < (R.c + (1 + Real.sqrt R.z) / 2 - R.z) * (1 - R.z) - (1 - 2 * R.z) := by
    linarith only [mul_lt_mul_of_pos_right h₀ (sub_pos.mpr H.z1), H.zp]
  have h₂ := mul_pos (sub_pos.mpr hs) h₁
  constructor
  · linarith only [ht, h₂, he, congrArg (·*R.z) he]
  · linarith only [hu, h₂, he, congrArg (·*R.z) he, mul_pos (sub_pos.mpr hs) (sub_pos.mpr H.z2)]

theorem capacity_large (h : 1 < R.π) (hl : 271 / 500 ≤ Real.sqrt R.z) :
    2 * R.rate * (1 - R.rate) * R.a < (1 - R.rate - R.rate ^ 2) * R.c ∧
    R.rate * R.a < (1 - R.rate - R.rate ^ 2) * R.c := by
  obtain ⟨h₁, h₂⟩ := H.at_root h hl
  have hk := H.z_half.trans (mul_lt_mul_of_pos_left H.bc (sub_pos.mpr H.z2))
  have hc := H.cp
  unfold Frame.rate
  constructor
  · field_simp
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.z1).le
    linarith only [mul_le_mul_of_nonneg_right h₁ hc.le, mul_lt_mul_of_pos_right hk
      (sub_pos.mpr H.zc)]
  · field_simp
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr H.z1).le
    linarith only [h₂, hk]

theorem rate_small (h : 1 < R.π) (hl : Real.sqrt R.z ≤ 271 / 500) :
    R.rate < 763 / 2000 := by
  rw [Frame.rate, div_lt_iff₀ H.cp]
  linarith only [H.root_gap h, Real.sq_sqrt H.zp.le, hl,
    mul_nonneg (Real.sqrt_nonneg R.z) (sub_nonneg.mpr hl)]

theorem capacity (h : 1 < R.π) :
    2 * R.rate * (1 - R.rate) * R.a < (1 - R.rate - R.rate ^ 2) * R.c ∧
    R.rate * R.a < (1 - R.rate - R.rate ^ 2) * R.c := by
  rcases le_total (271 / 500) (Real.sqrt R.z) with ht|ht
  · exact H.capacity_large h ht
  have hl := H.rate_small h ht
  have he : 2 * R.rate * (1 - R.rate) < 1 - R.rate - R.rate ^ 2 := by
    linarith only [hl, sq_nonneg (R.rate - 763 / 2000)]
  have hp : R.rate < 2 * R.rate * (1 - R.rate) := by
    linarith only [mul_lt_mul_of_pos_left hl H.rate_pos, H.rate_pos]
  exact ⟨mul_lt_mul_of_pos he H.ac (H.rate_pos.trans hp) H.cp,
    mul_lt_mul_of_pos (hp.trans he) H.ac H.rate_pos H.cp⟩

end Valid

end
end SPR.N8.Head11Gain
