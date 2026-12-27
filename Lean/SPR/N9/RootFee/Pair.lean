import SPR.N9.RootFee.First

/-!
# Eliminating the two early positions with one physical surcharge

At a the relevant quadratic is convex after capping the price at
one. Its value at r is negative, so its value at zero is positive.
The second reading uses the share bound without a cap.
-/

noncomputable section
namespace SPR.N9.RootFee
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

theorem origin {a r R c s H : ℝ} (ha : 0 ≤ a) (hr : a < r) (hR : r < R)
    (hc : R < c) (hh : 0 < H) (h₁ : H * (c - a) * (R - a) < (r - a) * (s - a)) :
    min 1 H * c * R < r * s := by
  let u := min 1 H
  have hp : 0 < u := lt_min one_pos hh
  have he : 0 ≤ 1 - u := sub_nonneg.mpr (min_le_left _ _)
  have h₂ : u * (c - a) * (R - a) < (r - a) * (s - a) := by
    refine lt_of_le_of_lt ?_ h₁
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_pos.mpr (hr.trans (hR.trans hc))).le)
      (sub_pos.mpr (hr.trans hR)).le
  change u * c * R < _
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hr).le
  have hr' := ha.trans_lt hr
  linarith only [mul_lt_mul_of_pos_left h₂ hr',
    mul_nonneg ha (mul_pos (mul_pos hp (sub_pos.mpr hR)) (sub_pos.mpr (hR.trans hc))).le,
    mul_nonneg (mul_nonneg (mul_nonneg he ha) hr'.le) (sub_pos.mpr hr).le]

theorem reduce {a r R c s z η I Q : ℝ} (ha : 0 ≤ a) (hr : a < r) (hR : r < R)
    (hc : R < c) (hs : c < s) (he : R < η) (hz : s < z) (hi : z < I) (hq : 0 < Q)
    (h : (c - a) * (η - a) * (I - a) < (r - a) * (s - a) * (z - a) * Q) :
    η * I / (Q * z * R) * (c - a) * (R - a) < (r - a) * (s - a) := by
  have h₁ := sub_pos.mpr (hr.trans (hR.trans hc))
  have h₂ := sub_pos.mpr (hr.trans (hR.trans he))
  have h₃ := sub_pos.mpr (hr.trans (hR.trans (hc.trans (hs.trans hz))))
  have h₄ := sub_pos.mpr ((sub_pos.mp h₃).trans hi)
  have h₅ := ha.trans_lt (hr.trans hR)
  have h₆ := ha.trans_lt (sub_pos.mp h₃)
  have h₇ : (c - a) * (η - a) * I < (r - a) * (s - a) * z * Q := by
    apply lt_of_mul_lt_mul_right _ h₃.le
    linarith only [mul_lt_mul_of_pos_right h h₆,
      mul_nonneg (mul_pos h₁ h₂).le (mul_nonneg ha (sub_pos.mpr hi).le)]
  field_simp
  linarith only [mul_lt_mul_of_pos_right h₇ h₅,
    mul_nonneg (mul_pos h₁ (h₆.trans hi)).le (mul_nonneg ha (sub_pos.mpr he).le)]

def allowance := (17 / 12) / RiseData.surcharge M

theorem allowance_pos : 0 < allowance M :=
  div_pos (by norm_num) (zero_lt_one.trans (PeakBand.surcharge M))

theorem unshift (hh : slow M) {t X Y : ℝ} (ht : t < e M) (hy : 0 < Y)
    (hu : inverseMax M * RiseData.surcharge M * X * (l M - t) < Y * (h M - t)) :
    X < Y * allowance M := by
  have hl := sub_pos.mpr (ht.trans (le' M))
  have hx := mul_lt_mul_of_pos_left (before M hh ht) hy
  apply lt_of_mul_lt_mul_left _ (mul_pos (inv_pos M) hl).le
  rw [allowance]
  have hv := zero_lt_one.trans (PeakBand.surcharge M)
  field_simp
  unfold price at hx
  apply lt_of_mul_lt_mul_right _ hl.le
  linarith only [hu,hx]

theorem first (hh : slow M) :
    min 1 (bill M) * c M * R M < r M * s M := by
  have hr := (rb M).trans (bR M)
  have hd := (ab M).trans (bz M)
  have hs := (ab M).trans (b_s M)
  have ht := unshift M hh (((ab M).trans (bR M)).trans (R_e M))
    (mul_pos (mul_pos (sub_pos.mpr (ar M)) (sub_pos.mpr hs)) (sub_pos.mpr hd))
    (X := (c M - a M) * (η M - a M) * (I M - a M)) (by linarith only [initial M])
  have hv := reduce M.init (ar M) hr (R_c M) (RiseData.cs M) (Rη M)
    (sz M) (zI M) (allowance_pos M) ht
  have hz := RiseData.zp M
  have he := (R_pos M).trans (Rη M)
  have hf := zero_lt_one.trans (PeakBand.surcharge M)
  have hR := R_pos M
  have hq : η M * I M / (allowance M * z M * R M) = bill M := by
    rw [bill,allowance]
    field_simp
  rw [hq] at hv
  apply origin M.init (ar M) hr (R_c M) _ hv
  rw [← hq]
  exact div_pos (mul_pos he (RiseData.ip M)) (mul_pos (mul_pos (allowance_pos M) hz) hR)

theorem second (hh : slow M) :
    bill M * (c M - R M) * R M * z M < (P M - R M) * s M * (R M - r M) := by
  have ht := unshift M hh ((bR M).trans (R_e M))
    (mul_pos (mul_pos (mul_pos (sub_pos.mpr (rb M)) (sub_pos.mpr (b_s M)))
      (sub_pos.mpr (bR M))) (sub_pos.mpr ((bR M).trans (E M).rs)))
    (X := b M * (c M - b M) * (η M - b M) * (I M - b M))
    (by linarith only [PeakChart.early_row M])
  have hv := PeakBand.share_b (rp M) (rb M) (bR M) (Rη M) (R_c M) (cP M)
    (Ps M) ((sz M).trans (zI M)) (allowance_pos M) ht
  have hz := RiseData.zp M
  have hf := zero_lt_one.trans (PeakBand.surcharge M)
  have hR := R_pos M
  rw [bill]
  rw [allowance] at hv
  field_simp at hv ⊢
  linarith only [hv]

end SPR.N9.RootFee
end
