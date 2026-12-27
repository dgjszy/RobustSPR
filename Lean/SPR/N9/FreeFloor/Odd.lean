import SPR.N9.FreeFloor.Even

/-!
# A common bound for the actual odd product and the unrecovered gap
-/

noncomputable section
namespace SPR.N9.FreePin.Layout
open FreeRate Terminal Terminal.Frame Polynomial
variable (C : Layout)

theorem odd_product_prefix :
    C.ω * C.η * (C.k + (C.n - C.ξ)) ≤ C.oddGap * (C.k - C.ξ) * (C.n - C.ξ) := by
  have h := C.oddAxis.initial_product
  rw [C.map_gap,Width115.Axis.prod,show C.oddAxis.α = C.zero by rfl] at h
  change (C.oddAxis.ρ - C.zero) * (C.oddAxis.π - C.zero)*
    (C.oddAxis.γ - C.zero + (C.oddAxis.δ - C.zero - (C.oddAxis.i - C.zero))) ≤
    C.oddGap * (C.oddAxis.γ - C.zero - (C.oddAxis.i - C.zero))*
      (C.oddAxis.δ - C.zero - (C.oddAxis.i - C.zero))
  simp only [sub_sub_sub_cancel_right]
  exact h

theorem odd_room_prefix :
    C.oddGap * (C.k * (C.k - C.ξ)) ≤ C.oddRoom * (C.n - C.K) * (C.k + (C.n - C.ξ)) := by
  have h := C.oddAxis.initial_room
  rw [C.map_gap,C.map_room,show C.oddAxis.α = C.zero by rfl] at h
  change C.oddGap * ((C.oddAxis.γ - C.zero)*
    (C.oddAxis.γ - C.zero - (C.oddAxis.i - C.zero))) ≤
    C.oddRoom * (C.oddAxis.δ - C.zero - (C.oddAxis.k - C.zero))*
      (C.oddAxis.γ - C.zero + (C.oddAxis.δ - C.zero - (C.oddAxis.i - C.zero)))
  simp only [sub_sub_sub_cancel_right]
  exact h

def oddPenalty :=
  C.oddGap / (C.k - C.ξ) + C.oddGap * (C.n - C.ξ) / ((C.k - C.z) * (C.k - C.z + (C.n - C.ξ)))

theorem oddPenalty_pos : 0 < C.oddPenalty := by
  have h := sub_pos.mpr (C.ξv.trans C.vn)
  have hz := sub_pos.mpr C.zk
  exact add_pos (div_pos C.oddGap_pos (sub_pos.mpr (C.ξv.trans C.vk)))
    (div_pos (mul_pos C.oddGap_pos h) (mul_pos hz (add_pos hz h)))

theorem Φ_inverse :
    (C.Φ C.k)⁻¹ = 1 + (C.oddGap / (C.k - C.ξ) + C.ω * C.η / (C.k * (C.k - C.ξ))) := by
  have := C.vpos.trans C.vk
  have := sub_pos.mpr (C.ξv.trans C.vk)
  rw [Φ,inv_div,oddGap]
  field_simp
  ring

theorem oddPenalty_bound :
    1 / (1 + C.oddPenalty) < C.Φ C.k := by
  rw [one_div,inv_lt_comm₀ (add_pos one_pos C.oddPenalty_pos) (C.Φ_pos C.vk.le),
    C.Φ_inverse,oddPenalty]
  apply add_lt_add_right
  apply add_lt_add_right
  have hx := sub_pos.mpr (C.ξv.trans C.vk)
  have h := sub_pos.mpr (C.ξv.trans C.vn)
  have hp := C.vpos.trans C.vk
  have hz := sub_pos.mpr C.zk
  have he := sub_lt_self C.k C.zpos
  have hh := mul_lt_mul he (add_le_add_left he.le (C.n - C.ξ)) (add_pos hz h) hp.le
  refine lt_of_le_of_lt ?_ (div_lt_div_of_pos_left (mul_pos C.oddGap_pos h)
    (mul_pos hz (add_pos hz h)) hh)
  rw [div_le_div_iff₀ (mul_pos hp hx) (mul_pos hp (add_pos hp h))]
  linarith only [mul_le_mul_of_nonneg_left C.odd_product_prefix hp.le]


end SPR.N9.FreePin.Layout
end
