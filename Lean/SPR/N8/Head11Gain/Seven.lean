import SPR.N8.Head11Gain.Unit

/-!
# The seven tenths bound on the remaining root ordering
-/

namespace SPR.N8.Head11Gain

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

variable (h : 1 < R.π)
include h

theorem root_gap : 1 + Real.sqrt R.z < 2 * R.c := by
  have h₀ := add_pos (mul_pos H.bpos (sub_pos.mpr H.c1)) (mul_pos H.zp (sub_pos.mpr H.bc))
  have h₁ := (lt_mul_of_one_lt_left h₀ h).trans H.price_π
  have h₂ : 2 * R.c * Real.sqrt R.z < 2 * R.c - 1 + R.z := by
    apply lt_of_mul_lt_mul_right _ H.bpos.le
    linarith only [h₁, mul_nonneg H.cp.le (sq_nonneg (R.b - Real.sqrt R.z)),
      congrArg (R.c*·) (Real.sq_sqrt H.zp.le)]
  have hs : Real.sqrt R.z < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using H.z1
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hs).le
  linarith only [h₂, Real.sq_sqrt H.zp.le]

theorem beta_z : R.β < R.z / R.c + R.z := by
  have h₁ : R.a / R.π < R.c :=
    (div_lt_iff₀ H.πp).mpr (H.ac.trans (lt_mul_of_one_lt_right H.cp h))
  refine H.β_rate.trans ?_
  rw [mul_add, mul_one, Frame.rate]
  exact add_lt_add_right ((mul_lt_mul_of_pos_left h₁ H.rate_pos).trans_eq
    (div_mul_cancel₀ _ H.cp.ne')) _

theorem beta_wide (hc : 19 / 25 ≤ R.c) : R.β < 7 / 10 := by
  have h₁ : R.z / R.c ≤ 25 / 19 * R.z := by
    exact (div_le_div_of_nonneg_left H.zp.le (by norm_num) hc).trans_eq (by ring)
  have h₂ : R.rate * (R.a / R.π) < (1 - 2 * R.z) / (2 * (1 - R.z)) := by
    have ha := H.z_half.trans (mul_lt_mul_of_pos_left H.bc (sub_pos.mpr H.z2))
    have hb := ha.trans (lt_mul_of_one_lt_right (mul_pos (sub_pos.mpr H.z2) H.cp) h)
    have hp := H.πp
    have hk := H.cp
    have hz := sub_pos.mpr H.z1
    unfold Frame.rate
    field_simp
    linarith only [hb]
  have ht : 25 / 19 * R.z + (1 - 2 * R.z) / (2 * (1 - R.z)) < 7 / 10 := by
    have hz := sub_pos.mpr H.z1
    field_simp
    linarith only [sq_nonneg (500 * R.z - 193)]
  refine H.β_rate.trans ?_
  rw [mul_add, mul_one]
  exact (add_lt_add_of_le_of_lt h₁ h₂).trans ht

/-- No assumption on the ordering of the two early odd roots ξ and c. -/
theorem seven : R.β < 7 / 10 := by
  rcases le_or_gt (19 / 25) R.c with hc|hc
  · exact H.beta_wide h hc
  have hs := H.root_gap h
  have hq := Real.sq_sqrt H.zp.le
  have hv := Real.sqrt_nonneg R.z
  have hh : 1 / 2 < R.c := by linarith only [hs, hv]
  have small {v : ℝ} (hl : v < R.c) (hp : 0 < v) (hz : R.z / v + R.z < 7 / 10) :
      R.β < 7 / 10 :=
    (H.beta_z h).trans ((add_lt_add_left (div_lt_div_of_pos_left H.zp hp hl) _).trans hz)
  rcases le_or_gt R.c (2 / 3) with hk|hk
  · apply small hh (by norm_num)
    have he : Real.sqrt R.z < 1 / 3 := by linarith only [hs, hk]
    linarith only [hq, mul_pos (sub_pos.mpr he) (add_pos_of_pos_of_nonneg
      (show (0:ℝ) < 1 / 3 by norm_num) hv)]
  · apply small hk (by norm_num)
    have he : Real.sqrt R.z < 13 / 25 := by linarith only [hs, hc]
    linarith only [hq, mul_pos (sub_pos.mpr he) (add_pos_of_pos_of_nonneg
      (show (0:ℝ) < 13 / 25 by norm_num) hv)]

end Valid

end
end SPR.N8.Head11Gain
