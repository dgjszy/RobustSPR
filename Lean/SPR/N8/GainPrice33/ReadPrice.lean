import SPR.N8.GainPrice33.TestPoint

/-!
# The two cleared tests imply the short price estimates
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame Fee33

theorem need_of_test (a b : Bool) (hz : R.z < 1 / 3) (hd : R.early)
    (hu : R.D < 3 / 8) (ha : if a then 2 / 7 ≤ R.D else R.D < 2 / 7)
    {h : ℝ} (hp : 0 < h) (hl : R.feeBase a ≤ h) (hr : h < 1) :
    R.Need h R.M₀ b := by
  obtain ⟨w, hw, hw', hk, he⟩ := H.price_point a hd hl hr
  have h₁ := small_nonneg a b H.zp hz H.Dp hu ha hw hw'
  simp only [Fee33.small] at h₁
  rw [he, R.n_eq, show R.z + R.D=R.C from R.gain_C,
    show R.n + R.D=R.δ by unfold Frame.D;ring] at h₁
  generalize (coords a R.z R.D w).2 = K at h₁ hk
  have hn := H.np
  have hc := H.Cp
  have hd' := H.δp
  have hz' := H.zp
  have hD := H.Dp
  have hm := sub_pos.mpr (H.D_lt hd)
  unfold Need pay squareCost M₀ cut
  cases b <;> simp only [Bool.false_eq_true, if_true, if_false] at h₁ ⊢ <;>
    field_simp <;>
    apply le_of_mul_le_mul_left _ (pow_pos hk 3) <;>
    first | linarith only [h₁] | apply le_of_mul_le_mul_left _ hd'; linarith only [h₁]

theorem large_of_test (hz : 1 / 3 ≤ R.z) (hd : R.early)
    (hu : R.z + 2 * R.D < 8 / 9) (p : R.AtPi) :
    R.Large R.H R.M₀ true := by
  obtain ⟨w, hw, hw', hk, he⟩ := H.price_point false hd (H.H₀_le p)
    (show R.H < 1 from sub_lt_self _ H.ip)
  have ht : 0 < 8 - 9 * R.z := by linarith only [H.Dp, hu]
  have hv : R.D / (8 - 9 * R.z) < 1 / 18 := by
    rw [div_lt_iff₀ ht]
    linarith only [hu]
  have h₁ := large_nonneg hz (by linarith only [ht]) (div_pos H.Dp ht) hv hw hw'
  unfold large at h₁
  dsimp only at h₁
  rw [mul_div_cancel₀ _ ht.ne', he, R.n_eq, show R.z + R.D=R.C from R.gain_C,
    show R.n + R.D=R.δ by unfold Frame.D;ring] at h₁
  generalize (coords false R.z R.D w).2 = K at h₁ hk
  have hn := H.np
  have hd' := H.δp
  have hm := sub_pos.mpr (H.D_lt hd)
  simp only [Large, pay, if_true, squareCost, M₀]
  field_simp
  apply le_of_mul_le_mul_left _ (pow_pos hk 3)
  linarith only [h₁]

end Valid

end
end SPR.N8.Tail33
