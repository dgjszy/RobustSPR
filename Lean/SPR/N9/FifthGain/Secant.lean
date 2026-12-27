import SPR.N9.FifthGain.Gap

/-!
# The strict fifth price at the earlier odd root

The intercept of the two physical readings of ψ at e is positive.
When its secant is nondecreasing the entire low-root quotient exceeds
one at both observed points.
-/

noncomputable section
namespace SPR.N9.FifthGain
open Pencil Pencil.Middle Split Chord9.Free

variable (M : Face)

/-- Continuation of the secant line to the earlier odd root. -/
def back := ψ M (v M) - (v M - e M) * slopeψ M

theorem price : slopeZ M * ψ M (v M) < G M (f M) * back M := by
  have ht := strict M
  unfold signal at ht
  unfold back
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (vf M)).le
  linarith only [mul_lt_mul_of_pos_right ht (sub_pos.mpr (ev M)),
    congrArg (fun t : ℝ => t * ψ M (v M)) (low_gap M),
    congrArg (fun t : ℝ => t * G M (f M) * (v M - e M)) (high_gap M)]

theorem back_pos : 0 < back M :=
  pos_of_mul_pos_right
    ((mul_pos (zero_lt_one.trans (slope_gt M))
      (ψ_pos M ((vf M).trans (fl M)))).trans (price M)) (G_pos M (vf M).le).le

theorem back_gap :
    ψ M (e M) - back M =
      highResidue M * (v M - e M) * (f M - e M) /
        ((l M - e M) * (l M - v M) * (l M - f M)) := by
  have hv := (vf M).trans (fl M)
  have he := (ev M).trans hv
  have h₁ := sub_pos.mpr he
  have h₂ := sub_pos.mpr hv
  have h₃ := sub_pos.mpr (fl M)
  rw [back,ψ_eval M he,ψ_eval M hv,slopeψ]
  field_simp
  ring

theorem back_lt : back M < ψ M (e M) := by
  have hv := (vf M).trans (fl M)
  rw [← sub_pos,back_gap]
  exact div_pos (mul_pos (mul_pos (high_pos M) (sub_pos.mpr (ev M)))
    (sub_pos.mpr ((ev M).trans (vf M))))
    (mul_pos (mul_pos (sub_pos.mpr ((ev M).trans hv)) (sub_pos.mpr hv))
      (sub_pos.mpr (fl M)))

/-- The case distinction can be made using only distances to the fourth weak root. -/
def rise := (l M - v M) * (l M - f M) ≤ highResidue M

theorem rising (h : rise M) :
    1 < G M (f M) ∧ G M (f M) < G M (v M) := by
  have hv := (vf M).trans (fl M)
  have hs : 0 ≤ slopeψ M :=
    sub_nonneg.mpr ((one_le_div (mul_pos (sub_pos.mpr hv) (sub_pos.mpr (fl M)))).mpr h)
  have hb : back M ≤ ψ M (v M) :=
    sub_le_self _ (mul_nonneg (sub_pos.mpr (ev M)).le hs)
  have hh : ψ M (v M) ≤ ψ M (f M) := by
    rw [← sub_nonneg,high_gap]
    exact mul_nonneg (sub_pos.mpr (vf M)).le hs
  have hf := G_pos M (vf M).le
  have hp := ψ_pos M hv
  refine ⟨(slope_gt M).trans ?_,?_⟩
  · exact lt_of_mul_lt_mul_right
      ((price M).trans_le (mul_le_mul_of_nonneg_left hb hf.le)) hp.le
  exact lt_of_mul_lt_mul_right
    ((mul_le_mul_of_nonneg_left hh hf.le).trans_lt (strict M)) hp.le

theorem low_lock (ht : rise M) :
    (s M - e M) * (z M - r M) < (c M - r M) * (z M - e M) := by
  have h₁ := (rising M ht).1.trans (rising M ht).2
  rw [G,one_lt_div (mul_pos (sub_pos.mpr (cv M)) (sub_pos.mpr (ev M)))] at h₁
  have hr := (rb M).trans ((bR M).trans ((Rη M).trans (ηe M)))
  have hv := (rc M).trans (cv M)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hv).le
  linarith only [mul_lt_mul_of_pos_right h₁ (sub_pos.mpr (hv.trans (vi M))),
    mul_pos (mul_pos (sub_pos.mpr (rc M)) (sub_pos.mpr hr)) (sub_pos.mpr (vi M))]

end SPR.N9.FifthGain
end
