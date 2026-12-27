import SPR.N9.Pencil.Cancel

/-!
# One common lower bound including both middle contacts
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Middle
variable (M : Limit.Model ptn) {t : ℝ}

def inverseMax := price M * po M / (pe M * base M * (E M).μ)
def cost := inverseMax M * (tracks M).threshold

theorem inv_pos : 0 < inverseMax M :=
  div_pos (mul_pos (positive M) (M.lead true))
    (mul_pos (mul_pos (M.lead false) (bp M)) (E M).μp)

theorem strict_bound (M : Face) :
    inverseMax M * (17/12) < cost M :=
  mul_lt_mul_of_pos_left (middle_rows M).1 (inv_pos M)

theorem lp (hl : (E M).π < t) (ha : w M 2 < t) (hb : t < w M 4) : 0 < left M t := by
  have hp := (tracks M).low.trans hl
  exact mul_pos (mul_pos (mul_pos (((H M).a0.trans_lt (H M).ar).trans hp)
    (sub_pos.mpr ha)) (sub_pos.mpr hb)) (sub_pos.mpr hp)

theorem pay {u : Bool} (hl : (E M).π < t) (hr : t < (E M).i)
    (ha : w M 2 < t) (hb : t < w M 4) (he : (M.D.Q u true).eval t = 0) :
    cost M * left M t * ((E M).i-t) * (k M-t) * ((E M).δ-t) * (E M).μ < right M u t := by
  have h := mul_lt_mul_of_pos_right (joint M hl hr).2 (used_pos M hr)
  rw [factor M hr] at h
  have hc := mul_lt_mul_of_pos_left h (mul_pos (M.lead true) (lp M hl ha hb))
  have h₀ : po M * left M t * (price M * (tracks M).threshold * used M t) <
      base M * (pe M * right M u t * (w M 7-t)) := by
    rw [equal M he]
    exact hc.trans_eq (mul_left_comm _ _ _)
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (lt₇ M hr)).le
  apply lt_of_mul_lt_mul_left _ (mul_pos (bp M) (M.lead false)).le
  rw [show base M * pe M * (right M u t * (w M 7-t)) =
    base M * (pe M * right M u t * (w M 7-t)) by ring]
  refine lt_of_eq_of_lt ?_ h₀
  rw [cost,inverseMax,used]
  field_simp [(bp M).ne',(E M).μp.ne',show pe M ≠ 0 from (M.lead false).ne']

end Middle
end
end SPR.N9.Pencil

