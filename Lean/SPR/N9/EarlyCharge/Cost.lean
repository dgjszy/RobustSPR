import SPR.N9.EarlyCharge.Lines

/-!
# Measuring both early charges at the upper even root

The cost keeps the actual high quotient at R. The odd gap can be
measured from R after charging for the true ratio η / R.
-/

noncomputable section
namespace SPR.N9.EarlyCharge
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

def fee := base M * η M / R M

theorem principal : I M < base M :=
  lt_mul_of_one_lt_right (RiseData.ip M) (PeakBand.surcharge M)

theorem excess :
    I M + z M * (η M - R M) / R M < fee M := by
  have hr := R_pos M
  have hi := principal M
  rw [fee]
  field_simp
  linarith only [mul_lt_mul_of_pos_right hi (hr.trans (Rη M)),
    mul_pos (sub_pos.mpr (zI M)) (sub_pos.mpr (Rη M))]

theorem advance : base M + 2 * (η M - R M) < fee M := by
  have hr := R_pos M
  have he : 2 * R M < base M := by
    linarith only [(E M).rs,total M,zI M,principal M]
  rw [fee,lt_div_iff₀ hr]
  linarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr (Rη M))]

theorem cut₁ :
    z M + (e M - R M) + (z M - P M) / 2 < fee M := by
  linarith only [advance M,half M,Rη M]

theorem cut₂ :
    z M + 2 * (e M - R M) + (z M - P M) / 4 < fee M := by
  linarith only [advance M,double M]

def allowance := (h M - R M) / ((l M - R M) * (inverseMax M * RiseData.surcharge M))
def bill := fee M * (inverseMax M * (l M - R M)) / ((h M - R M) * z M)

theorem below : R M < l M := (R_e M).trans (RootFee.le' M)

theorem allow_pos : 0 < allowance M :=
  div_pos (sub_pos.mpr ((below M).trans (lh M)))
    (mul_pos (sub_pos.mpr (below M)) (mul_pos (inv_pos M)
      (zero_lt_one.trans (PeakBand.surcharge M))))

theorem rate :
    η M * I M / (allowance M * z M * R M) = bill M := by
  have hr := R_pos M
  have hz := RiseData.zp M
  have hh := sub_pos.mpr ((below M).trans (lh M))
  rw [allowance,bill,fee,base]
  field_simp

theorem bill_pos : 0 < bill M := by
  rw [← rate]
  exact div_pos (mul_pos ((R_pos M).trans (Rη M)) (RiseData.ip M))
    (mul_pos (mul_pos (allow_pos M) (RiseData.zp M)) (R_pos M))

theorem unshift {t X Y : ℝ} (ht : t < R M) (hy : 0 < Y)
    (hu : inverseMax M * RiseData.surcharge M * X * (l M - t) < Y * (h M - t)) :
    X < Y * allowance M := by
  have hd := mul_pos (sub_pos.mpr (below M)) (mul_pos (inv_pos M)
    (zero_lt_one.trans (PeakBand.surcharge M)))
  rw [allowance,← mul_div_assoc,lt_div_iff₀ hd]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (ht.trans (below M))).le
  linarith only [mul_lt_mul_of_pos_right hu (sub_pos.mpr (below M)),
    mul_pos (mul_pos hy (sub_pos.mpr ht)) (sub_pos.mpr (lh M))]

end SPR.N9.EarlyCharge
end
