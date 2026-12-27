import SPR.N9.TwoPoles.Cost

/-!
# The late bound with the two end losses and the original fourth root
-/
namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 SPR.N8.Lower44
variable (C : Chart)

theorem head_price {t : ℝ} (ht : C.h ≤ t) :
    0 < C.headPrice t ∧ C.headPrice t < 1 := by
  have hc := (C.cd.trans C.dh).trans_le ht
  have hτ := sub_pos.mpr (C.τc.trans hc)
  have he := C.ηc.trans hc
  have hη := C.τr.trans (C.ra.trans (C.aρ.trans C.ρη))
  exact ⟨mul_pos (div_pos (sub_pos.mpr hc) hτ) (div_pos (sub_pos.mpr he) hτ),
    (mul_lt_of_lt_one_right (div_pos (sub_pos.mpr hc) hτ)
      ((div_lt_one hτ).mpr (sub_lt_sub_left hη _))).trans
      ((div_lt_one hτ).mpr (sub_lt_sub_left C.τc _))⟩

theorem last_cost : 0 < C.post C.l ∧ C.post C.l < 1 := by
  have hx := sub_pos.mpr (C.xh.trans C.hl)
  have hb := sub_pos.mpr (C.βh.trans C.hl)
  have hp := div_pos (sub_pos.mpr C.jl) hx
  exact ⟨mul_pos hp (div_pos (sub_pos.mpr C.νl) hb),
    (mul_lt_of_lt_one_right hp
      ((div_lt_one hb).mpr (sub_lt_sub_left (C.βh.trans C.hν) _))).trans
      ((div_lt_one hx).mpr (sub_lt_sub_left (C.xh.trans C.hj) _))⟩

theorem late_cost {L : Twin.Pair} (h : C.Fact L) :
    C.leadPrice C.h * (C.headPrice C.h * C.post C.h) <
      C.leadPrice C.l * (C.headPrice C.l * C.post C.l) := by
  have hh := C.last_quote h
  rw [C.at_weak h le_rfl (.inl rfl),C.at_weak h C.hl.le (.inr rfl)] at hh
  apply lt_of_mul_lt_mul_left _ (C.gp false).le
  simp only [mul_assoc] at hh ⊢
  exact hh

theorem late_drop : C.lossY C.l < C.lossY C.h := by
  rw [lossY,lossY,div_lt_div_iff₀ (sub_pos.mpr (C.yh.trans C.hl)) (sub_pos.mpr C.yh)]
  linear_combination mul_pos (sub_pos.mpr C.hl) (sub_pos.mpr (C.βk.trans C.ky))

/-- A strict version of (461), retaining the finite last pole. -/
theorem late_budget {L : Twin.Pair} (h : C.Fact L) :
    C.lossD C.h * (C.headPrice C.h * C.post C.h) <
      C.lossD C.l * (C.headPrice C.l * C.post C.l) := by
  have hu := C.prices_pos (le_refl C.h)
  have hv := C.prices_pos C.hl.le
  have hb := mul_pos hv.1 (mul_pos (C.head_price C.hl.le).1 C.last_cost.1)
  have hs := C.late_cost h
  unfold leadPrice at hs
  have h₁ := C.ph
  have hy := C.late_drop
  apply lt_of_mul_lt_mul_right _ (div_pos (sq_pos_of_pos hu.2.1) h₁).le
  calc
    _ < C.lossD C.l * (C.headPrice C.l * C.post C.l) * (C.lossY C.l ^ 2/C.l) := by
      simpa only [div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm] using hs
    _ < _ := mul_lt_mul_of_pos_left (div_lt_div₀ (by gcongr; exact hv.2.1.le)
      C.hl.le (sq_nonneg _) h₁) hb

end
end SPR.N9.Pole44.Chart
