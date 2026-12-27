import SPR.N8.Short33.Angle

/-!
# A uniform lower bound on the short interval price
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem n2 (hc : R.C ≤ 1) : R.n ≤ 2 := by
  have h := H.zC.trans_le hc
  unfold Frame.z at h
  linarith only [h]

theorem sm_bound (hc : R.C ≤ 1) : R.m < 3 * R.s := by
  rw [Frame.s, ← mul_div_assoc, lt_div_iff₀ (add_pos H.np H.mp)]
  linarith only [mul_pos H.mp (by linarith only [H.n2 hc, H.m1] : 0 < 3 - (R.n + R.m))]

theorem charge (hc : R.C ≤ 1) : R.z * R.δ < R.C * (R.n - R.s) := by
  have h := H.s_lt
  have hs := mul_le_of_le_one_left H.sp.le hc
  unfold Frame.z Frame.C Frame.D at *
  linarith only [h, hs]

theorem floor_bound (hc : R.C ≤ 1) : 4 * (R.n - R.s) ≤ 5 * R.floor := by
  have hx : 0 < R.n - R.s := sub_pos.mpr ((H.sm.trans H.m1).trans H.n1)
  have hs := H.sm_bound hc
  have hu : 0 < 1 + R.m - R.s := by linarith only [H.sm]
  rw [Frame.floor, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 5)]
  apply le_min
  · linarith only [H.np, H.sp]
  · rw [← mul_div_assoc, le_div_iff₀ hu]
    have h₁ : (R.n - R.s) * (1 + R.m / 3) ≤ R.n + R.s := by
      linarith only [mul_le_mul_of_nonneg_right (H.n2 hc) H.mp.le,
        mul_pos H.sp H.mp, hs]
    have h₂ : 4 * (1 + R.m - R.s) < 5 * (1 + R.m / 3) := by linarith only [hs, H.m1]
    linarith only [h₁, mul_lt_mul_of_pos_left h₂ hx]

theorem tA_bound (hc : R.C ≤ 1) : 4 ≤ 5 * R.tA := by
  have hz := H.zp
  have hd := H.δp
  unfold Frame.tA
  field_simp
  linarith only [H.charge hc, mul_le_mul_of_nonneg_left (H.floor_bound hc) H.Cp.le]

theorem low_pay (hc : R.C ≤ 1) : 1 ≤ R.lowA + R.lowA * R.tA := by
  have hw := H.wp
  unfold Frame.lowA
  field_simp
  linarith only [H.tA_bound hc, H.w1]

theorem low_demand (h : R.Low) (hs : 0 < R.σ) : R.Demand R.lowA (R.lowA * R.tA) 1 :=
  H.finite_demand h hs H.lowA_pos (H.low_factor (H.low_short h).le)
    (H.low_pay (H.low_short h).le)

end Valid

end
end SPR.N8.Tail33
