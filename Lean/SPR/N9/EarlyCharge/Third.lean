import SPR.N9.EarlyCharge.Share

/-!
# Opposite bound from the third and the two same-angle readings

After the secant comparison, bound one simple factor at P and
the other at s. This keeps the saving s − P on the right.
-/

noncomputable section
namespace SPR.N9.EarlyCharge
open Pencil Split Chord9.Free FifthGain
open Pencil.Middle (inverseMax inv_pos)

variable (M : Face)

def auxiliary := (P M - R M) * (s M - P M) / ((P M - c M) * (s M - e M))

theorem aux_pos : 0 < auxiliary M :=
  div_pos (mul_pos (sub_pos.mpr (E M).rs) (sub_pos.mpr (Ps M)))
    (mul_pos (sub_pos.mpr (cP M)) (sub_pos.mpr ((eP M).trans (Ps M))))

theorem ratios :
    (u M - R M) * (u M - P M) ≤ auxiliary M * (u M - c M) * (u M - e M) := by
  have ha : (u M - R M) * (P M - c M) < (P M - R M) * (u M - c M) := by
    linarith only [mul_pos (sub_pos.mpr (R_c M)) (sub_pos.mpr (Pu M))]
  have hb : (u M - P M) * (s M - e M) < (s M - P M) * (u M - e M) := by
    linarith only [mul_pos (sub_pos.mpr (eP M)) (sub_pos.mpr (us M))]
  have hc := sub_pos.mpr (cP M)
  have he := sub_pos.mpr ((eP M).trans (Ps M))
  have ht := mul_lt_mul ha hb.le (mul_pos (sub_pos.mpr (Pu M)) he)
    (mul_pos (sub_pos.mpr (E M).rs) (sub_pos.mpr (cu M))).le
  rw [auxiliary,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos hc he)]
  linarith only [ht]

theorem third :
    RootFee.price M * s M * (z M - e M) * (l M - e M) * (1 - U M) <
      (s M - r M) * (h M - e M) * (s M - P M) := by
  have hv := PeakChart.cut (RootFee.rp M) (rc M) (cu M) (us M) (sz M) (zl M)
    (lh M) (eu M) (aux_pos M) (strengthen M).1 (ratios M) (PeakChart.third_row M)
  have hc := sub_pos.mpr (cP M)
  have he := sub_pos.mpr ((eP M).trans (Ps M))
  have hp := sub_pos.mpr (E M).rs
  change RootFee.price M * _ * _ * _ < _ at hv
  rw [U]
  rw [auxiliary] at hv
  field_simp at hv ⊢
  linarith only [hv]

end SPR.N9.EarlyCharge
end
