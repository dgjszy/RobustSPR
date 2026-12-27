import SPR.N9.LastOdd.Physical

/-!
# Keep the second lower even root before bounding the odd root

The early span comparison also holds with the actual i in place of v.
This controls the next root K without locating either root individually.
-/
namespace SPR.N9.FreePin.Layout
noncomputable section
open SPR.N8 Terminal Terminal.Frame ProjectedGap
variable (C : Layout)

/-- The pivot of the window bound may be kept all the way to i. -/
theorem inside_span :
    C.lastReach * (C.d - C.i) < (C.d - C.z) * (C.x - C.i) := by
  obtain ⟨R, h⟩ := C.obtain_tail
  obtain ⟨L, hv, he⟩ := h.compare
  have hw := (C.realFifth L).fixed_window hv (sub_lt_sub_right C.ny C.ω)
    (sub_lt_sub_right C.jp C.ω) (sub_lt_sub_right C.pq C.ω) (C.tail_ratio h he)
  simp only [Twelve.Frame.earlyWeight, Twelve.Frame.window, Twelve.Frame.latePenalty,
    moved, sub_sub_sub_cancel_right] at hw
  have hw' : C.frontWeight * (C.q - C.x) * (C.d - C.z) * (C.x - C.i) <
    (C.q - C.z) * (C.i - C.z) * (C.x - C.d) := by
    unfold frontWeight
    simp only [sub_sub_sub_cancel_right]
    exact hw
  unfold lastReach reach
  rw [show C.q - C.z - (C.x - C.z) = C.q - C.x by ring, div_mul_eq_mul_div,
    div_lt_iff₀ C.reach_bound.1]
  linarith only [hw']

/-- A scalar lower estimate on i, relative to z. -/
def innerFloor (T : ℝ) := (C.d - C.z) * (T - (C.x - C.z)) / (T - (C.d - C.z))

theorem inside_floor {T : ℝ} (hx : C.x - C.z < T) (ht : T ≤ C.lastReach) :
    C.innerFloor T < C.i - C.z := by
  have hd := (sub_lt_sub_right C.dx C.z).trans hx
  have hi := C.iK.trans (C.Kv.trans C.vd)
  rw [innerFloor, div_lt_iff₀ (sub_pos.mpr hd)]
  linarith only [C.inside_span, mul_le_mul_of_nonneg_right ht (sub_pos.mpr hi).le]

/-- Refine the estimate of the second lower odd root using the third lower
odd root and the same width, before discarding the physical origin. -/
theorem odd_head : C.ξ < C.η + C.first.t + (C.k - C.K) := by
  obtain ⟨R, h⟩ := C.obtain_tail
  obtain ⟨L, _⟩ := h.compare
  have ho := (Room115.odd_free C L).first_budget.open₀
  simp only [Twelve.Frame.Fifth.lost, realFifth, moved] at ho
  have hw : C.ω < C.first.t := by
    have hz := C.ωα.trans C.αz
    unfold z at hz
    exact hz.trans (sub_lt_self _ C.pos)
  linarith only [ho, hw]

end
end SPR.N9.FreePin.Layout
