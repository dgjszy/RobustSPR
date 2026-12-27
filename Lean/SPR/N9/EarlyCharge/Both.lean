import SPR.N9.EarlyCharge.Cost

/-!
# Early constraints without the high quotient case split

The first position can be zero. In addition to the capped bound at
zero, retain a separate inequality with the full payment.
-/

noncomputable section
namespace SPR.N9.EarlyCharge
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

theorem first :
    bill M * (c M - a M) * (R M - a M) < (r M - a M) * (s M - a M) := by
  have hr := (rb M).trans (bR M)
  have hd := (ab M).trans (bz M)
  have hs := (ab M).trans (b_s M)
  have ht := unshift M ((ab M).trans (bR M))
    (mul_pos (mul_pos (sub_pos.mpr (ar M)) (sub_pos.mpr hs)) (sub_pos.mpr hd))
    (X := (c M - a M) * (η M - a M) * (I M - a M)) (by linarith only [RootFee.initial M])
  rw [← rate]
  exact RootFee.reduce M.init (ar M) hr (R_c M) (RiseData.cs M) (Rη M)
    (sz M) (zI M) (allow_pos M) ht

theorem capped :
    min 1 (bill M) * c M * R M < r M * s M :=
  RootFee.origin M.init (ar M) ((rb M).trans (bR M)) (R_c M) (bill_pos M) (first M)

theorem full :
    bill M * (c M - r M) * R M < r M * (s M - r M) := by
  have hv := first M
  have hr := (rb M).trans (bR M)
  have hp := RootFee.rp M
  have had := sub_pos.mpr (ar M)
  have hc := sub_pos.mpr (rc M)
  have hs := sub_pos.mpr ((ar M).trans ((rc M).trans (RiseData.cs M)))
  have ha : bill M * (c M - a M) * R M < r M * (s M - a M) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ((ar M).trans hr)).le
    linarith only [mul_lt_mul_of_pos_right hv (R_pos M),
      mul_nonneg M.init (mul_pos (sub_pos.mpr hr) hs).le]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr ((ar M).trans (rc M))).le
  linarith only [mul_lt_mul_of_pos_right ha hc,
    mul_pos (mul_pos hp had) (sub_pos.mpr (RiseData.cs M))]

theorem second :
    bill M * (c M - R M) * R M * z M < (P M - R M) * s M * (R M - r M) := by
  have ht := unshift M (bR M)
    (mul_pos (mul_pos (mul_pos (sub_pos.mpr (rb M)) (sub_pos.mpr (b_s M)))
      (sub_pos.mpr (bR M))) (sub_pos.mpr ((bR M).trans (E M).rs)))
    (X := b M * (c M - b M) * (η M - b M) * (I M - b M))
    (by linarith only [PeakChart.early_row M])
  have hv := PeakBand.share_b (RootFee.rp M) (rb M) (bR M) (Rη M) (R_c M) (cP M)
    (Ps M) ((sz M).trans (zI M)) (allow_pos M) ht
  have hz := RiseData.zp M
  have hf := allow_pos M
  have hR := R_pos M
  rw [← rate]
  field_simp
  linarith only [hv]

end SPR.N9.EarlyCharge
end
