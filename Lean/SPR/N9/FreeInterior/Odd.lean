import SPR.N9.FreeInterior.Value

/-!
# The odd width gives a positive decreasing remainder without differentiation
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

def oddPivot := C.K + C.oddGap
def oddSurplus := C.oddGap * (C.K - C.η) - C.ω * (C.ξ - C.ω)
def oddSecond := C.ω * (C.ξ - C.ω) * (C.K - C.ω)
def gapCost (t : ℝ) := C.oddSurplus / (t - C.η) + C.oddSecond / ((t - C.η) * (t - C.ω))

theorem oddSurplus_pos : 0 < C.oddSurplus := sub_pos.mpr C.ω_bound
theorem oddSecond_pos : 0 < C.oddSecond :=
  mul_pos (mul_pos C.origin (sub_pos.mpr (C.ωz.trans C.zξ)))
    (sub_pos.mpr (C.ωz.trans C.zK))

theorem gapCost_pos {t : ℝ} (ht : C.v ≤ t) : 0 < C.gapCost t := by
  have hη := sub_pos.mpr (C.η_v.trans_le ht)
  have hω := sub_pos.mpr (C.ω_v.trans_le ht)
  exact add_pos (div_pos C.oddSurplus_pos hη) (div_pos C.oddSecond_pos (mul_pos hη hω))

theorem pivot_eq {t : ℝ} (ht : C.v ≤ t) :
    (t - C.K) * C.Φ t = t - C.oddPivot + C.gapCost t := by
  have hη := sub_pos.mpr (C.η_v.trans_le ht)
  have hω := sub_pos.mpr (C.ω_v.trans_le ht)
  unfold Φ gapCost oddPivot oddSurplus oddSecond oddGap
  field_simp
  ring

theorem gapCost_anti {x y : ℝ} (hx : C.v ≤ x) (hy : x < y) :
    C.gapCost y < C.gapCost x := by
  have hη := sub_pos.mpr (C.η_v.trans_le hx)
  have hω := sub_pos.mpr (C.ω_v.trans_le hx)
  have hi := sub_lt_sub_right hy C.η
  have hj := sub_lt_sub_right hy C.ω
  exact add_lt_add (div_lt_div_of_pos_left C.oddSurplus_pos hη hi)
    (div_lt_div_of_pos_left C.oddSecond_pos (mul_pos hη hω)
      (mul_lt_mul hi hj.le hω (hη.trans hi).le))

theorem oddPivot_lt : C.oddPivot < C.k := by
  have hh := C.room_pos
  unfold oddPivot
  unfold oddRoom at hh
  linarith only [hh]

theorem odd_at_v :
    C.fifthScale * ((C.oddPivot - C.v) * (C.N - C.v)) < (C.k - C.v) * (C.n - C.v) := by
  have he := C.oddAxis.upper (add_pos C.vpos C.pos).le
  rw [C.map_gap,add_sub_right_comm C.oddAxis.k,C.from_axis,C.from_axis C.oddAxis.n,
    C.from_axis C.oddAxis.γ,C.from_axis C.oddAxis.δ] at he
  rw [oddPivot,add_sub_right_comm C.K,← C.map_scale,div_mul_eq_mul_div,
    div_lt_iff₀ C.oddAxis.gp,mul_comm _ C.oddAxis.g]
  exact he


end SPR.N9.FreePin.Layout
end
