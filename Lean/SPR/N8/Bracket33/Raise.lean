import SPR.N8.Bracket33.Weights

/-!
# Raising P to D after pairing the fifth and sixth readings
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem P_upper : (R.P + R.z) / (R.P + R.E) < R.C / (R.C + R.m) := by
  have hd : R.C = R.D + R.z := by unfold Frame.C Frame.D Frame.z; ring
  rw [div_lt_div_iff₀ (add_pos H.Pp H.Ep) (add_pos H.Cp H.mp), hd]
  have he : R.E = R.z + R.m := by unfold Frame.E Frame.z Frame.m; ring
  rw [he]
  linarith only [mul_pos (sub_pos.mpr H.PD) H.mp]

theorem P_lower : R.P / (R.P + R.E) < R.D / (R.C + R.m) := by
  rw [div_lt_div_iff₀ (add_pos H.Pp H.Ep) (add_pos H.Cp H.mp),
    show R.C + R.m = R.D + R.E by unfold Frame.C Frame.m Frame.D Frame.E; ring]
  linarith only [mul_pos (sub_pos.mpr H.PD) H.Ep]

end Valid

namespace Test

variable {R : Frame} (T : Test R) (H : Valid R)

include H

theorem ratio {a b : ℝ} (hab : 1 ≤ a + b) (hv : a * R.m ≤ T.V)
    (hs : (a + b) * R.m ≤ T.V + T.X) (he : T.e ≤ R.n)
    (hx : 0 < T.e - 1 + T.X) :
    T.Z / (T.e - 1 + T.X) ≤ (R.z + (1 - a) * R.m) / (R.z + b * R.m) := by
  have hp := T.Zpos H hx
  have hz : T.Z ≤ R.z + (1 - a) * R.m := by
    unfold Z Frame.z Frame.m at *
    linarith only [he, hv]
  have hm := mul_nonneg (sub_nonneg.mpr hab) H.mp.le
  have hd : 0 < R.z + b * R.m := by linarith only [hp, hz, hm]
  have h₁ : (a + b - 1) * R.m ≤ T.e - 1 + T.X - T.Z := by
    unfold Z Frame.m at *
    linarith only [hs]
  rw [div_le_div_iff₀ hx hd]
  linarith only [mul_le_mul_of_nonneg_right hz hm,
    mul_le_mul_of_nonneg_left h₁ (hp.trans_le hz).le]

theorem raised_first {a b : ℝ} (hab : 1 ≤ a + b) (hv : a * R.m ≤ T.V)
    (hs : (a + b) * R.m ≤ T.V + T.X) (he : T.e ≤ R.n)
    (hx : 0 < T.e - 1 + T.X) :
    (R.z - R.g) / (R.E - R.g) <
      (R.z + (1 - a) * R.m) / (R.z + b * R.m) * (R.C / (R.C + R.m)) *
        ((R.Q + R.z) / (R.Q + R.E)) := by
  apply (T.first H hx).trans_le
  have hr := T.ratio H hab hv hs he hx
  have hp := div_pos (T.Zpos H hx) hx
  have hd := div_pos (add_pos H.Qp H.zp) (add_pos H.Qp H.Ep)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hr H.P_upper.le
    (div_pos (add_pos H.Pp H.zp) (add_pos H.Pp H.Ep)).le (hp.trans_le hr).le) hd.le

theorem raised_second {u w : ℝ} (hu : 0 < u)
    (hy : u * R.priceY ≤ (R.y - T.e + T.J R.y) / (R.p - R.y))
    (hz : 0 < T.Z) (hw : T.Z ≤ w) :
    R.g / (R.E - R.g) < w / (u * R.base * (R.C + R.m)) * (R.Q / (R.Q + R.E)) := by
  apply (T.second H hu hy).trans_le
  have hf := mul_pos hu H.base_pos
  have hd := H.Dp
  have hr := div_le_div_of_nonneg_right hw (mul_pos hf hd).le
  have h := mul_le_mul hr H.P_lower.le
    (div_pos H.Pp (add_pos H.Pp H.Ep)).le (div_pos (hz.trans_le hw) (mul_pos hf hd)).le
  rw [show w / (u * R.base * R.D) * (R.D / (R.C + R.m)) = w / (u * R.base * (R.C + R.m)) by
    field_simp] at h
  exact mul_le_mul_of_nonneg_right h (div_pos H.Qp (add_pos H.Qp H.Ep)).le

end Test

end
end SPR.N8.Tail33
