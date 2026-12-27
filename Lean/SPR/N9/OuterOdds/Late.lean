import SPR.N9.HarmonicGap.Physical
import SPR.N9.TwoPoles.Physical

/-!
# A joint lower bound on the third weak root

The same two readings of the lower quadratic give a rational estimate
independent of the early roots and a quadratic estimate retaining both.
-/
noncomputable section
namespace SPR.N9.OuterOdds
open HarmonicGap

variable (C : Pole44.Chart)

/-- Complement of the distance ratio with numerator x minus the first mark. -/
def gap (t : ℝ) := (t - C.x) / (t - C.τ)

theorem complement {t : ℝ} (ht : C.τ < t) :
    1 - gap C t = (C.x - C.τ) / (t - C.τ) := by
  have hh := sub_pos.mpr ht
  unfold gap
  field_simp
  ring

theorem gap_pos {t : ℝ} (ht : C.x < t) : 0 < gap C t :=
  div_pos (sub_pos.mpr ht) (sub_pos.mpr (C.τc.trans (C.cd.trans (C.dx.trans ht))))

theorem gap_lt {t : ℝ} (ht : C.x < t) : gap C t < 1 :=
  (div_lt_one (sub_pos.mpr (C.τc.trans (C.cd.trans (C.dx.trans ht))))).mpr
    (sub_lt_sub_left (C.τc.trans (C.cd.trans C.dx)) _)

theorem gap_diff {t : ℝ} (ht : C.h < t) :
    (gap C t - gap C C.h) / ((1 - gap C t) * gap C C.h) =
      (t - C.h) / (C.h - C.x) := by
  have hh := sub_pos.mpr C.τh
  have hx := sub_pos.mpr (C.τc.trans (C.cd.trans C.dx))
  have hr := sub_pos.mpr (C.τh.trans ht)
  have hu := sub_pos.mpr C.xh
  rw [complement C (C.τh.trans ht), gap, gap]
  field_simp
  ring

/-- Unscaled form. In particular this does not divide by the difference j - ν. -/
theorem post_pair :
    C.headPrice C.h * (((C.j - C.h) / (C.h - C.x)) *
      ((C.ν - C.h) / (C.h - C.x))) < 1 := by
  obtain ⟨N,hn⟩ := C.lowerFactor
  have hb := C.late_budget hn
  have hb' : C.headPrice C.h * C.post C.h < C.post C.l := by
    apply lt_of_mul_lt_mul_left _ (C.prices_pos (le_refl C.h)).1.le
    exact hb.trans (mul_lt_mul (decrease C.dx C.xh C.hl)
      (mul_le_of_le_one_left C.last_cost.1.le (C.head_price C.hl.le).2.le)
      (mul_pos (C.head_price C.hl.le).1 C.last_cost.1) (C.prices_pos (le_refl C.h)).1.le)
  have hl := hb'.trans C.last_cost.2
  rw [Pole44.Chart.post, ← neg_sub C.j C.h, ← neg_sub C.ν C.h,
    neg_div, neg_div, neg_mul_neg] at hl
  apply lt_trans _ hl
  apply mul_lt_mul_of_pos_left _ (C.head_price le_rfl).1
  apply mul_lt_mul_of_pos_left _ (div_pos (sub_pos.mpr C.hj) (sub_pos.mpr C.xh))
  exact div_lt_div_of_pos_left (sub_pos.mpr C.hν) (sub_pos.mpr C.βh)
    (sub_lt_sub_left C.xβ _)

/-- Earlier factors can both be paid for by h - x. -/
theorem head_floor : gap C C.h ^ 2 < C.headPrice C.h := by
  have ht := sub_pos.mpr C.τh
  have hp := gap_pos C C.xh
  rw [sq, Pole44.Chart.headPrice]
  have hc := C.cd.trans C.dx
  exact mul_lt_mul
    (div_lt_div_of_pos_right (sub_lt_sub_left hc _) ht)
    (div_lt_div_of_pos_right (sub_lt_sub_left (C.ηc.trans hc) _) ht).le
    hp (div_pos (sub_pos.mpr (hc.trans C.xh)) ht).le

/-- The harmonic estimate rules out simultaneous collapse near the fourth contact. -/
theorem outer_sum :
    gap C C.j + gap C C.ν - 1 < gap C C.h := by
  have h₁ := sub_pos.mpr C.hj
  have h₂ := sub_pos.mpr C.hν
  have h₃ := sub_pos.mpr C.xh
  have hs := (mul_lt_mul_of_pos_right (head_floor C)
    (mul_pos (div_pos h₁ h₃) (div_pos h₂ h₃))).trans (post_pair C)
  have ht := sub_pos.mpr C.τh
  unfold gap at hs
  field_simp at hs
  have hj := sub_pos.mpr (C.τh.trans C.hj)
  have hn := sub_pos.mpr (C.τh.trans C.hν)
  have hx := sub_pos.mpr (C.τc.trans (C.cd.trans C.dx))
  unfold gap
  field_simp
  linarith only [mul_pos hx (sub_pos.mpr hs)]

end SPR.N9.OuterOdds
end
