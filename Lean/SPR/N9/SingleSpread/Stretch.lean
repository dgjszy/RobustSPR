import SPR.N9.SingleSpread.Opening

/-!
# Pay for the shift with the stretch of the actual fifth row
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout
variable (t : Layout) {e : ℝ}

/-- The true value can be replaced by any lower bound L below u−ev. -/
theorem rise_above {L : ℝ} (he : 0 < e) (hl : L + e * t.v < t.u) (hi : t.i ≤ L) :
    (t.x - t.i) / (t.x - L) * (1 + e) < t.stretch := by
  have hu := one_pos.trans t.up
  have hv := one_pos.trans t.vp
  have hc := hl.trans t.uv
  have hq : L < t.v := (lt_add_of_pos_right _ (mul_pos he hv)).trans hc
  have hm : (t.v - t.u) * (1 + e) < t.v - L := by linarith only [hl,mul_pos he hu]
  rw [stretch,div_mul_eq_mul_div,div_lt_div_iff₀
    (sub_pos.mpr (hq.trans t.xv)) (sub_pos.mpr t.uv)]
  linarith only [mul_lt_mul_of_pos_left hm (sub_pos.mpr t.ix),
    mul_nonneg (sub_pos.mpr t.xv).le (sub_nonneg.mpr hi)]

theorem rise_below {L : ℝ} (hl : L + e * t.v < t.u) (hi : L ≤ t.i) :
    t.i / (2 * t.i - L) * (1 + e) < t.stretch := by
  have hp := one_pos.trans t.wi
  have hv := one_pos.trans t.vp
  have hu := sub_pos.mpr t.uv
  have hm : (t.v - t.u) * (1 + e) * t.v < (t.v - t.i) * (t.v + (t.i - L)) := by
    linarith only [mul_lt_mul_of_pos_left hl hu,
      mul_pos (one_pos.trans t.up) (sub_pos.mpr t.iu),
      mul_nonneg (sub_pos.mpr t.iu).le (sub_nonneg.mpr hi)]
  rw [stretch,div_mul_eq_mul_div,div_lt_div_iff₀
    (show 0 < 2 * t.i - L by linarith only [hp,hi]) hu]
  apply (mul_lt_mul_iff_left₀ hv).mp
  linarith only [mul_lt_mul_of_pos_left hm hp,
    mul_nonneg (sq_nonneg (t.v - t.i)) (sub_nonneg.mpr hi)]

def chargeRatio := if t.i ≤ t.barrier then
    (t.x - t.i) / (t.x - t.barrier) else t.i / (2 * t.i - t.barrier)

theorem compensated (he : 0 < e) (hl : t.barrier + e * t.v < t.u) :
    t.chargeRatio * (1 + e) < t.stretch := by
  rw [chargeRatio]
  split
  · exact t.rise_above he hl (by assumption)
  · exact t.rise_below hl (by linarith)

end SPR.N9.SingleScale.Layout
end
