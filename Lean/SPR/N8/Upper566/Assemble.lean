import SPR.N8.Upper566.Units
import SPR.N8.Middle.Exclusion

/-!
# The remaining corners with their exact contacts
-/

namespace SPR.N8.Upper566

noncomputable section

open Polynomial General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {t a b w v x m p q : Fin W.chart.rows}
  (R : W.Regular) (H : Pattern W.chart W.left W.right t a b w v x m p q)

open Lower44 Five

variable (L : Twin.Pair)

variable (hp : ∀ z, (View.spectrum K W.poly false true false).eval z =
  scale W false * (place R H).P L z)
include hp

theorem upper (z : ℝ) :
    (read R H L).P L z = (read R H L).X z * (read R H L).hi z +
      (read R H L).T z * ((read R H L).g * (read R H L).lowerOdd z) := by
  apply mul_left_cancel₀ (amplitudes R H).2.1.ne'
  rw [← oddLow]
  have ha := hp z
  rw [View.spectrum, eval_add, eval_mul, eval_mul, eval_mul, eval_X,
    (amplitudes R H).2.2.2, axis R H L, ← ratio R H L] at ha
  change scale W false * (place R H).P L z = scale W false *
    ((place R H).X z * trueE W false true z + _ )
  rw [← evenAt R H L, ← ha]
  ring

theorem lower (z : ℝ) : (View.spectrum K W.poly false false false).eval z =
    scale W false * (read R H L).S z := by
  have hx := W.even_difference false false z
  rw [hp, (amplitudes R H).2.2.2, ← ratio R H L] at hx
  rw [eq_sub_of_add_eq hx, Reading.S, Reading.width]
  change scale W false * (place R H).P L z -
      scale W false * (read R H L).e * (place R H).X z * (ev false (evenWidth K)).eval z =
    scale W false * ((place R H).P L z - (place R H).X z *
      ((read R H L).e * (ev false (evenWidth K)).eval z))
  ring

theorem right (z : ℝ) : (View.spectrum K W.poly false true true).eval z =
    scale W false * (read R H L).K z := by
  rw [spectrum_gap, hp, axis R H L, Reading.K, Reading.gap]
  change scale W false * (read R H L).P L z + _ =
    scale W false * ((read R H L).P L z + _ * (_ * (D K false).eval z))
  ring

theorem left (z : ℝ) : (View.spectrum K W.poly false false true).eval z =
    scale W false * (read R H L).Q z := by
  rw [spectrum_gap, lower R H L hp, axis R H L, Reading.Q, Reading.gap]
  change _ = scale W false * ((read R H L).S z + _ * (_ * (D K false).eval z))
  ring

/-- The witness supplies all nine contacts and all three additional
nonnegativity conditions, with the two widths left unchanged. -/
theorem valid : (read R H L).Valid := by
  have hs := (amplitudes R H).2.1
  refine ⟨evenGap R H L, oddGap R H L, upper R H L hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have he := W.atNode_zero false t
    dsimp only at he
    rw [H.1.2.2.2.2.2.2.1] at he
    exact (mul_eq_zero.mp ((lower R H L hp (W.atNode false t)).symm.trans he)).resolve_left hs.ne'
  · have he := W.atNode_zero false x
    dsimp only at he
    rw [H.1.2.2.2.2.2.2.2.2.2.1] at he
    exact (mul_eq_zero.mp ((lower R H L hp (W.atNode false x)).symm.trans he)).resolve_left hs.ne'
  · have he := W.atNode_zero false v
    dsimp only at he
    rw [H.2.2.2.1] at he
    exact (mul_eq_zero.mp ((left R H L hp (W.atNode false v)).symm.trans he)).resolve_left hs.ne'
  · have he := W.atNode_zero false w
    dsimp only at he
    rw [H.2.1] at he
    exact (mul_eq_zero.mp ((right R H L hp (W.atNode false w)).symm.trans he)).resolve_left hs.ne'
  · have he := W.atNode_zero false p
    dsimp only at he
    rw [H.2.2.2.2.2.1] at he
    exact (mul_eq_zero.mp ((right R H L hp (W.atNode false p)).symm.trans he)).resolve_left hs.ne'
  · have he := W.atNode_zero false q
    dsimp only at he
    rw [H.2.2.2.2.2.2.2.1] at he
    exact (mul_eq_zero.mp ((right R H L hp (W.atNode false q)).symm.trans he)).resolve_left hs.ne'
  · exact fun z hz => nonneg_of_mul_nonneg_right
      ((lower R H L hp z).symm.trans_ge (W.spectrum_nonneg _ _ _ z hz)) hs
  · exact fun z hz => nonneg_of_mul_nonneg_right
      ((left R H L hp z).symm.trans_ge (W.spectrum_nonneg _ _ _ z hz)) hs
  · exact fun z hz => nonneg_of_mul_nonneg_right
      ((right R H L hp z).symm.trans_ge (W.spectrum_nonneg _ _ _ z hz)) hs

omit hp in
theorem obtainReading (h : test W.chart W.cuts = true) : ∃ A : Reading, A.Valid := by
  have hh := of_decide_eq_true h
  have hr : W.Regular := ⟨hh.1.1, hh.1.2.1⟩
  obtain ⟨L, he⟩ := factor hr hh
  exact ⟨_, valid hr hh L he⟩

end
end SPR.N8.Upper566
