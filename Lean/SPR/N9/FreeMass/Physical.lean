import SPR.N9.FreeMass.Chart

/-!
# The odd gap, the common price and the two endpoints of the available interval
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem oddGap_pos : 0 < C.oddGap := C.map_gap ▸ C.oddAxis.gap_pos

theorem room_pos : 0 < C.oddRoom := by
  rw [← C.map_room,Width115.Axis.opening]
  linarith only [C.oddAxis.room]

theorem ω_bound : C.ω * (C.ξ - C.ω) < C.oddGap * (C.K - C.η) := by
  have h := C.oddAxis.extra_pos
  rw [Width115.Axis.extra,C.map_gap] at h
  change 0 < C.oddGap * (C.oddAxis.k - C.oddAxis.π) -
    (C.oddAxis.ρ - C.zero) * (C.oddAxis.i - C.oddAxis.ρ) at h
  change (C.oddAxis.ρ - C.zero) * (C.oddAxis.i - C.zero - (C.oddAxis.ρ - C.zero)) <
    C.oddGap * (C.oddAxis.k - C.zero - (C.oddAxis.π - C.zero))
  linarith only [h]

theorem second_bound :
    C.ω * C.η < C.oddGap * (C.K - C.ξ + C.oddGap) := by
  have h := C.oddAxis.uniform
  rw [Width115.Axis.prod,C.map_gap,show C.oddAxis.α = C.zero by rfl] at h
  change (C.oddAxis.ρ - C.zero) * (C.oddAxis.π - C.zero) <
    C.oddGap * (C.oddAxis.k - C.zero - (C.oddAxis.i - C.zero) + C.oddGap)
  linarith only [h]

theorem odd_price :
    C.fifthScale * ((C.K - C.z + C.oddGap) * (C.N - C.z)) < (C.k - C.z) * (C.n - C.z) := by
  have he := C.oddAxis.upper C.origin_lo.le
  rw [C.map_gap,add_sub_right_comm C.oddAxis.k,C.from_axis,C.from_axis C.oddAxis.n,
    C.from_axis C.oddAxis.γ,C.from_axis C.oddAxis.δ] at he
  rw [← C.map_scale,div_mul_eq_mul_div,div_lt_iff₀ C.oddAxis.gp,mul_comm _ C.oddAxis.g]
  exact he

theorem spacing_floor : 0 ≤ C.N - C.n - C.oddRoom :=
  C.map_excess ▸ C.oddAxis.excess_nonneg

theorem spacing_ceiling :
    C.oddMass * (C.N - C.n - C.oddRoom) <
      (C.N - C.z + (C.K - C.z) + (C.ξ - C.z)) * (C.oddRoom * (C.n - C.K - C.oddGap)) := by
  rw [← C.map_mass,← C.map_excess,← C.map_three,← C.map_bill]
  exact C.oddAxis.moved_spacing C.origin_lo.le C.origin_hi

theorem scale_floor :
    C.oddMass * (1 - C.fifthScale) < C.oddRoom * (C.n - C.K - C.oddGap) := by
  rw [← C.map_mass,← C.map_scale,← C.map_bill]
  exact C.oddAxis.moved_loss C.origin_lo.le C.origin_hi

theorem scale_ceiling : C.fifthScale ≤ 1 := by
  rw [← C.map_scale,div_le_one C.oddAxis.gp,← sub_nonneg,C.oddAxis.top_eq]
  exact C.oddAxis.width.coeff 4

theorem odd_late (t : ℝ) :
    C.n - t + C.oddRoom + (C.K + C.ξ + t) * (1 - C.fifthScale) ≤ C.fifthScale * (C.N - t) := by
  have he := C.oddAxis.late_strength (t + C.zero)
  rw [C.map_scale,C.map_room,C.from_axis,C.from_axis C.oddAxis.n] at he
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_
    (sub_nonneg.mpr C.scale_ceiling))) he
  change C.oddAxis.k - C.zero + (C.oddAxis.i - C.zero) + t ≤
    C.zero + C.oddAxis.i + C.oddAxis.k + (t + C.zero)
  linarith only [C.pos]


end SPR.N9.FreePin.Layout
end
