import SPR.N9.TwinFee.Tangent

/-!
# A closed calculus of secants for ordered affine poles
-/
namespace SPR.N9.TwinFee
noncomputable section

open SecPair RightPair

/-- J is the secant relative to the last value, K the corresponding
derivative rate. Both are lower bounds. -/
structure Quote (P : Span) (F : Jet) (K J : ℝ) : Prop where
  price : Price F (1 + P.gap * J) K
  slope : 0 ≤ K
  rise : K ≤ J

namespace Quote

variable {P : Span} {F G : Jet} {K J a b : ℝ}

theorem sec (h : Quote P F K J) : 0 ≤ J := h.slope.trans h.rise

theorem pole (ha : a < P.p) :
    Quote P (P.shift a)⁻¹ (1 / (P.q - a)) (1 / (P.p - a)) := by
  have x := sub_pos.mpr ha
  have y := sub_pos.mpr (ha.trans P.lt)
  refine ⟨?_, by positivity, one_div_le_one_div_of_le x (by linarith [P.lt])⟩
  rw [show 1 + P.gap * (1 / (P.p - a)) = (P.q - a) / (P.p - a) by
    unfold Span.gap
    field_simp
    ring]
  exact Price.pole P ha

theorem down (h : Down F) : Quote P F 0 0 :=
  ⟨by simpa using Price.down h, le_rfl, le_rfl⟩

theorem mul (h : Quote P F K J) (k : Quote P G a b) :
    Quote P (F * G) (K + a) (J + (1 + P.gap * J) * b) := by
  have x := h.sec
  have y := k.sec
  have z := P.pos
  refine ⟨?_, add_nonneg h.slope k.slope, ?_⟩
  · convert h.price.mul k.price (by positivity) (by positivity) using 1
    ring
  exact add_le_add h.rise (k.rise.trans
    (le_mul_of_one_le_left y (le_add_of_nonneg_right (by positivity))))

theorem times (h : Quote P F K J) (k : Down G) : Quote P (F * G) K J := by
  simpa using h.mul (down k)

theorem under (h : Quote P F K J) (ha : a < P.p) :
    Quote P ((P.shift a)⁻¹ * F) (1 / (P.q - a) + K)
      (1 / (P.p - a) + (P.q - a) / (P.p - a) * J) := by
  have x := sub_pos.mpr ha
  convert (pole ha).mul h using 1
  unfold Span.gap
  field_simp
  ring

end Quote

end
end SPR.N9.TwinFee
