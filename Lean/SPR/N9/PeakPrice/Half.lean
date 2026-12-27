import SPR.N9.FifthGain.UpperQuarter

/-!
# A low-root lower bound with no high roots or gain parameters

The odd shift cancels the moving even pole. After the first ordinary
even coefficient is applied, the remaining expression is divisible
by the positive second upper even root.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Pencil Pencil.Middle Split Chord9.Free FifthGain

variable (M : Face)

theorem after_shift (ht : lifted M) :
    z M * slack M * V M (P M) < (z M + P M) * V M 0 := by
  have hz : 0 < z M := (E M).ip
  have hk : 0 < K M := (E M).kp
  have hs := slack_K M ht
  have hv := gain_pos M ((Pu M).trans (uK M))
  have hh : z M * slack M * K M < (z M + P M) * (K M - P M) := by
    field_simp at hs
    linarith only [hs]
  apply lt_of_mul_lt_mul_right _ hk.le
  linarith only [mul_lt_mul_of_pos_right hh hv,mul_lt_mul_of_pos_left
    (tilt M (P_pos M) ((Pu M).trans (uK M))) (add_pos hz (P_pos M))]

theorem half_price (ht : lifted M) :
    (z M-c M)*(P M-R M) < 2*z M*(c M-R M) := by
  have hz : 0 < z M := (E M).ip
  have hp := P_pos M
  have hc := c_pos M
  have hd : 0 < P M - R M := sub_pos.mpr (E M).rs
  have ha := add_pos hp (R_pos M)
  have hh : z M*(P M-c M)*(P M+R M) < c M*(P M-R M)*(z M+P M) := by
    apply lt_of_mul_lt_mul_left _ hz.le
    linarith only [mul_lt_mul_of_pos_right (paid_pole M ht) (mul_pos hz ha),
      mul_lt_mul_of_pos_right (after_shift M ht) (mul_pos (mul_pos hc hd) ha),
      mul_lt_mul_of_pos_left (top_cap M) (mul_pos (mul_pos hc hd) (add_pos hz hp))]
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [hh]

theorem half_b (ht : lifted M) :
    (z M-c M)*(P M-b M) < 2*z M*(c M-b M) := by
  have hz : 0 < z M := (E M).ip
  linarith only [half_price M ht,mul_pos (add_pos hz (c_pos M)) (sub_pos.mpr (bR M))]

theorem odd_harmonic (ht : lifted M) :
    (s M-e M)*z M < (z M-s M)*e M := by
  have hr : 0 < r M := M.wp 1 (by decide) (by decide)
  have hc := mul_pos hr (sub_pos.mpr ((eP M).trans (Pz M)))
  have hz : 0 < z M := (E M).ip
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr ((rc M).trans ((cP M).trans (Pz M)))).le
  linarith only [mul_lt_mul_of_pos_right (FifthGain.lock M ht) hz,
    mul_pos (sub_pos.mpr (sz M)) hc]

end SPR.N9.PeakPrice
end
