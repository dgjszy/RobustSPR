import SPR.N8.Turn11.Prices

/-!
# Raising a quotient with both occurrences of the intercept shifted
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Test

variable {R : Frame} (T : Test R) (H : Valid R)

include H

theorem shift_ratio {d a b : ℝ} (hab : 1 ≤ a + b) (hv : a * R.m ≤ T.V)
    (hs : (a + b) * R.m ≤ T.V + T.X) (he : T.e ≤ 1 + d)
    (hx : 0 < T.e - 1 + T.X) :
    T.Z / (T.e - 1 + T.X) ≤ (d + (1 - a) * R.m) / (d + b * R.m) := by
  have hp := T.Zpos H hx
  have hz : T.Z ≤ d + (1 - a) * R.m := by
    unfold Z Frame.m at *
    linarith only [he, hv]
  have hm := mul_nonneg (sub_nonneg.mpr hab) H.mp.le
  have hd : 0 < d + b * R.m := by linarith only [hp, hz, hm]
  have h₁ : (a + b - 1) * R.m ≤ T.e - 1 + T.X - T.Z := by
    unfold Z Frame.m at *
    linarith only [hs]
  rw [div_le_div_iff₀ hx hd]
  linarith only [mul_le_mul_of_nonneg_right hz hm,
    mul_le_mul_of_nonneg_left h₁ (hp.trans_le hz).le]

theorem shift_first {d a b : ℝ} (hab : 1 ≤ a + b) (hv : a * R.m ≤ T.V)
    (hs : (a + b) * R.m ≤ T.V + T.X) (he : T.e ≤ 1 + d)
    (hx : 0 < T.e - 1 + T.X) :
    (R.z - R.g) / (R.E - R.g) <
      (d + (1 - a) * R.m) / (d + b * R.m) * (R.C / (R.C + R.m)) * ((R.Q + R.z) / (R.Q + R.E)) := by
  apply (T.first H hx).trans_le
  have hr := T.shift_ratio H hab hv hs he hx
  have hp := div_pos (T.Zpos H hx) hx
  have hd := div_pos (add_pos H.Qp H.zp) (add_pos H.Qp H.Ep)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hr H.P_upper.le
    (div_pos (add_pos H.Pp H.zp) (add_pos H.Pp H.Ep)).le (hp.trans_le hr).le) hd.le

end Test

end
end SPR.N8.Tail33
