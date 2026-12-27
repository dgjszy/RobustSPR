import SPR.N9.TwinFee.Share

/-!
# Combining lower bounds for the same two readings
-/
namespace SPR.N9.TwinFee
noncomputable section

open SecPair RightPair

/-- A price with the same lower bound on the difference quotient
and on the terminal logarithmic derivative. -/
abbrev Rate (P : Span) (F : Jet) (s : ℝ) := Price F (1 + P.gap * s) s

namespace Rate
variable {P : Span} {F G : Jet} {a b : ℝ}

theorem relax (h : Rate P F a) (hb : b ≤ a) : Rate P F b :=
  h.weaken (add_le_add_right (mul_le_mul_of_nonneg_left hb P.pos.le) _) hb

theorem product (h : Rate P F a) (k : Rate P G b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Rate P (F * G) (a + b) := by
  have hp := P.pos
  refine (h.mul k (by positivity) (by positivity)).weaken ?_ le_rfl
  linarith only [show 0 ≤ P.gap * a * (P.gap * b) by positivity]

theorem ratio (h : a ≤ b) (hp : b < P.p) :
    Rate P (P.shift a * (P.shift b)⁻¹) ((b - a) / ((P.q - a) * (P.q - b))) := by
  have ha := h.trans_lt hp
  have hq := sub_pos.mpr (ha.trans P.lt)
  have hb := sub_pos.mpr hp
  refine (Price.ratio P ha hp).weaken ?_ le_rfl
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ P.pos.le
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) (mul_pos hq hb)
    (mul_le_mul_of_nonneg_left (show P.p - b ≤ P.q - b by linarith [P.lt]) hq.le)

theorem initial (ha : 0 ≤ a) (h : a ≤ b) (hp : b < P.p) :
    Rate P (P.shift a * (P.shift b)⁻¹) ((b - a) / P.q^2) := by
  refine relax (ratio h hp) ?_
  have hb := sub_pos.mpr (hp.trans P.lt)
  have hc := sub_pos.mpr ((h.trans_lt hp).trans P.lt)
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) (mul_pos hc hb)
    (by
      rw [sq]
      exact mul_le_mul (sub_le_self _ ha) (sub_le_self _ (ha.trans h)) hb.le (by linarith))

end Rate

end
end SPR.N9.TwinFee
