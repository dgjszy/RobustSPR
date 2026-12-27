import SPR.N9.RiseCover.LowerRoot

/-!
# Price at the upper end of the p interval

The fraction (p+r)/(p+r+2p(1−r)) increases in r and decreases in p.
Keeping the second direction is necessary when bounding the loss.
-/

noncomputable section
namespace SPR.N9.RiseCover.Inside

def ratio (p r : ℝ) := (p+r)/(p+r+2*p*(1-r))

variable {p q r t : ℝ}

theorem den (hp : 0 < p) (hr : 0 ≤ r) (ht : r < 1) :
    0 < p+r+2*p*(1-r) :=
  add_pos (add_pos_of_pos_of_nonneg hp hr) (mul_pos (by positivity) (sub_pos.mpr ht))

theorem ratio_lt (hp : 0 < p) (hr : 0 ≤ r) (ht : r < 1) :
    ratio p r < 1 :=
  (div_lt_one (den hp hr ht)).mpr
    (lt_add_of_pos_right _ (mul_pos (by positivity) (sub_pos.mpr ht)))

theorem left (hp : 0 < p) (hq : p ≤ q) (hr : 0 ≤ r) (ht : r < 1) :
    ratio q r ≤ ratio p r := by
  rw [ratio,ratio,div_le_div_iff₀ (den (hp.trans_le hq) hr ht) (den hp hr ht)]
  linarith only [mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hq)) (sub_nonneg.mpr ht.le)]

theorem right (hp : 0 < p) (hr : 0 ≤ r) (he : r ≤ t) (ht : t < 1) :
    ratio p r ≤ ratio p t := by
  rw [ratio,ratio,div_le_div_iff₀ (den hp hr (he.trans_lt ht)) (den hp (hr.trans he) ht)]
  linarith only [mul_nonneg (mul_pos hp (add_pos hp one_pos)).le (sub_nonneg.mpr he)]

variable {s : State} {b : Cell ℝ} (h : Inside s b)
include h

omit h in
theorem R0 : 0 ≤ b.R := le_max_left _ _
theorem Wpos : 0 < b.W :=
  div_pos (add_pos_of_pos_of_nonneg h.up_pos R0)
    (den h.up_pos R0 (h.root_cap.trans_lt s.ri))

theorem Wi : b.W < 1 := ratio_lt h.up_pos R0 (h.root_cap.trans_lt s.ri)

theorem W_le : b.W ≤ ratio s.p s.r :=
  (right h.up_pos R0 h.root_cap s.ri).trans (left s.pp h.hi.le s.rp.le s.ri)

theorem drop_lt : b.drop < 1 := by
  have hd : 0 < b.D := s.dp.trans h.dM
  have hh := max_lt (by norm_num : (0:ℝ) < 1) ((sub_lt_self b.P hd).trans h.up_lt)
  exact (mul_lt_of_lt_one_left h.Wpos hh).trans h.Wi

theorem e_cap : s.e ≤ b.E := by
  have he : (s.p-s.d)*b.W*(1-s.e) ≤ s.p-s.e := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.W_le (sub_nonneg.mpr s.ds.le))
      (sub_nonneg.mpr s.ei.le))
    rw [ratio,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (den s.pp s.rp.le s.ri)]
    exact s.low
  rw [Cell.E,le_div_iff₀ (sub_pos.mpr h.drop_lt)]
  have hi := sub_pos.mpr s.ei
  unfold Cell.drop
  rcases max_choice 0 (b.P-b.D) with hh|hh
  · rw [hh]
    linarith only [s.eu,h.hi]
  rw [hh]
  have hp := mul_lt_of_lt_one_right h.Wpos (sub_lt_self 1 s.ep)
  linarith only [he,mul_pos (sub_pos.mpr h.dM) (mul_pos h.Wpos hi),
    mul_pos (sub_pos.mpr h.hi) (sub_pos.mpr (hp.trans h.Wi))]

end SPR.N9.RiseCover.Inside
end
