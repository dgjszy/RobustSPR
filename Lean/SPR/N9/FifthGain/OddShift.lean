import SPR.N9.FifthGain.HalfPole

/-!
# Recovering the odd root displacement in the compensation for K

The same first-row product controls the loss of the low secant.
Substitute it before replacing e by P. The retained displacement
then absorbs the dangerous part of the denominator K − P.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

theorem η_pos : 0 < η M := (R_pos M).trans (Rη M)
theorem Pz : P M < z M := (E M).si
theorem Ps : P M < s M := (Pu M).trans (us M)

theorem odd_K : z M + e M - η M < K M := by
  have hi : I M < K M := M.bands true false false false 1 2 (by decide)
  linarith only [odd_cap M,ig M,hi]

theorem eta_paid (ht : lifted M) :
    (s M-P M)*(z M*z M-η M*c M) < c M*(z M-P M)*(z M+e M-η M-P M) := by
  have hz : 0 < z M := (E M).ip
  have hr : 0 < r M := M.wp 1 (by decide) (by decide)
  have he : η M * c M < r M * z M :=
    (first_product M ht).trans (mul_lt_mul_of_pos_left (sz M) hr)
  have hc : c M * (z M - P M) < z M * (z M - c M) := by
    linarith only [mul_lt_mul_of_pos_left (below_half M ht) hz,mul_pos (c_pos M) (P_pos M)]
  linarith only [mul_lt_mul_of_pos_left (low_lock M (implies_rise M ht)) hz,
    mul_lt_mul_of_pos_right he (sub_pos.mpr (sz M)),
    mul_lt_mul_of_pos_right hc (sub_pos.mpr (eP M))]

theorem absorb_eta (ht : lifted M) :
    z M * z M * (z M + e M - η M) < (z M * z M - η M * c M) * (z M + P M) := by
  have hz : 0 < z M := (E M).ip
  have hc : c M * (z M + P M) < z M * z M := by
    linarith only [mul_lt_mul_of_pos_left (below_half M ht) hz,
      mul_lt_mul_of_pos_left (Pz M) (c_pos M)]
  linarith only [mul_lt_mul_of_pos_left hc (η_pos M),
    mul_lt_mul_of_pos_left (eP M) (mul_pos hz hz)]

theorem compensate (ht : lifted M) :
    z M * z M * (s M - P M) * K M <
      c M * (z M - P M) * (z M + P M) * (K M - P M) := by
  have hz : 0 < z M := (E M).ip
  have hp := P_pos M
  have hs := sub_pos.mpr (Ps M)
  have hc := mul_pos (c_pos M) (sub_pos.mpr (Pz M))
  have hk : 0 < K M := (E M).kp
  have he : 0 < z M + e M - η M := by linarith only [hz,ηe M]
  have hd := add_pos hz hp
  apply lt_of_mul_lt_mul_right _ he.le
  linarith only [mul_lt_mul_of_pos_right (absorb_eta M ht) (mul_pos hs hk),
    mul_lt_mul_of_pos_right (eta_paid M ht) (mul_pos hd hk),
    mul_lt_mul_of_pos_left (odd_K M) (mul_pos (mul_pos hc hd) hp)]

/-- This is the relative residual available at the third row. -/
def slack := z M * (s M - P M) / (c M * (z M - P M))

theorem slack_pos : 0 < slack M :=
  div_pos (mul_pos (E M).ip (sub_pos.mpr (Ps M))) (mul_pos (c_pos M) (sub_pos.mpr (Pz M)))

theorem slack_unit (ht : lifted M) : slack M < 1 :=
  (div_lt_one (mul_pos (c_pos M) (sub_pos.mpr (Pz M)))).mpr (gap_low M ht)

theorem slack_K (ht : lifted M) :
    slack M < (1 + P M / z M) * (1 - P M / K M) := by
  have hz : 0 < z M := (E M).ip
  have hk : 0 < K M := (E M).kp
  have hc := c_pos M
  have hp := sub_pos.mpr (Pz M)
  rw [slack]
  field_simp
  linarith only [compensate M ht]

end SPR.N9.FifthGain
end
