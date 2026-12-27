import SPR.N9.PeakPrice.Low

/-!
# Both comparisons at the same actual maximizing row

The bound still contains the full value of the low product, so its
application does not require either sign of the fifth high slope.
-/

noncomputable section
namespace SPR.N9.PeakPrice
open Secant Pencil Split

variable {M : Face} (p : Peak M) {b : ℝ}

theorem shift_drop (hb : b < (low M).R) :
    highPair M (y M) * (1-b*p.x) < highPair M p.x * (1-b*y M) := by
  have hr := (low M).RH.trans (low M).hi
  have hu := p.gap.le.trans (small M _).le
  have hh := sub_pos.mpr (Low.prod p.xp hu (hb.trans hr))
  have he := low_drop (low M) p.xp p.gap (small M _).le hb
  have ha := mul_pos (Middle.inv_pos M) (high_pos M (row M p.j p.hj))
  have hf : 0 < (low M).full p.x := by rw [p.hit] at ha; exact (reading M _).symm ▸ ha
  apply lt_of_mul_lt_mul_right _ hf.le
  linarith only [mul_lt_mul_of_pos_right (Chord9.cross p) hh,
    mul_lt_mul_of_pos_left he (show 0 < highPair M p.x from high_pos M _)]

abbrev top (M : Face) := w M 5 / i M
abbrev left (M : Face) := w M 4 / i M
abbrev right (M : Face) := (H M).i / i M

theorem crest (hb : b < (low M).R) (hl : 1 < left M) (hr : 1 < right M) :
    (top M-b) * (low M).full p.x <
      Middle.inverseMax M * ((left M-b)*(1-right M*p.x) + (right M-b)*(1-left M*p.x)) := by
  have hi := hb.trans ((low M).RH.trans (low M).hi)
  have hu := p.gap.le.trans (small M _).le
  have h := high p.gap (Low.prod p.xp hu hi) (Low.prod (pp M _) (small M _).le hi)
    (domain M _) (domain M _) (hi.trans hl) (hi.trans hr) (shift_drop p hb)
  have he : (low M).full p.x = Middle.inverseMax M * highPair M p.x := by
    rw [p.hit]
    exact reading M _
  rw [he,mul_left_comm]
  exact mul_lt_mul_of_pos_left h (Middle.inv_pos M)

private theorem major {a x : ℝ} (ha : 1 < a) (hb : b < 1) (hx : 0 < x) (hu : x ≤ 1) :
    (1-a*x)*(1-b) < (a-b)*(1-x) := by
  linarith only [mul_pos (sub_pos.mpr ha) (sub_pos.mpr
    (show b*x < 1 from by exact Low.prod hx hu hb))]

include p in
theorem size (hb : b < (low M).R) (hl : 1 < left M) (hr : 1 < right M)
    (hs : (low M).s + (low M).P ≤ 1) :
    (top M-b)*(1-b) < 2 * Middle.inverseMax M * (left M-b)*(right M-b) := by
  have hi := hb.trans ((low M).RH.trans (low M).hi)
  have hu := p.gap.le.trans (small M _).le
  have hh : left M < top M := div_lt_div_of_pos_right
    (M.wm 4 5 (by decide) (by decide) (by decide)) (ip M)
  have h₁ := major hr hi p.xp hu
  have h₂ := major hl hi p.xp hu
  have hm := Middle.inv_pos M
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (p.gap.trans (small M _))).le
  linarith only [mul_lt_mul_of_pos_left (floor_one (low M) p.xp hu hs)
      (mul_pos (sub_pos.mpr (hi.trans (hl.trans hh))) (sub_pos.mpr hi)),
    mul_lt_mul_of_pos_right (crest p hb hl hr) (sub_pos.mpr hi),
    mul_lt_mul_of_pos_left h₁ (mul_pos hm (sub_pos.mpr (hi.trans hl))),
    mul_lt_mul_of_pos_left h₂ (mul_pos hm (sub_pos.mpr (hi.trans hr)))]

end SPR.N9.PeakPrice
end
