import SPR.N9.ThreeMoves.Forbidden
import SPR.N9.ThreeMoves.Rates

/-!
# The sharper pressure comparison, on the original chart or its true inverse
-/
namespace SPR.N9.Relocate.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

/-- One and the same positive gain must fail one of the three physical tests. -/
theorem three_moves :
    C.rate C.v * C.multiplierRatio C.y ≤ C.rate C.y * C.multiplierRatio C.v := by
  by_contra! h
  obtain ⟨g,hg,hm,hu,hl⟩ := C.pick_gain h
  exact C.forbidden hg ⟨C.middle_gain hg hm,C.upper_gain hu,C.lower_gain hl⟩

theorem ratio_grows : C.multiplierRatio C.v < C.multiplierRatio C.y := by
  have hv := C.vd.trans C.dx
  have hy := C.kn.trans C.ny
  have h₁ : (C.v-C.K)/(C.v-C.i) < (C.y-C.K)/(C.y-C.i) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (C.iK.trans C.Kv))
      (sub_pos.mpr (C.iK.trans (C.Kv.trans C.vy)))]
    linarith only [mul_pos (sub_pos.mpr C.iK) (sub_pos.mpr C.vy)]
  have step {a b : ℝ} (ha : C.v < a) (hb : b < C.y) (hab : a < b) :
      (C.v-a)/(C.v-b) < (C.y-a)/(C.y-b) := by
    apply lt_trans (b := (1:ℝ))
    · rw [div_lt_iff_of_neg (sub_neg.mpr (ha.trans hab)),one_mul]
      exact sub_lt_sub_left hab _
    rw [lt_div_iff₀ (sub_pos.mpr hb),one_mul]
    exact sub_lt_sub_left hab _
  have hk := div_pos_of_neg_of_neg (sub_neg.mpr hv) (sub_neg.mpr (hv.trans C.xk))
  have hn := div_pos_of_neg_of_neg (sub_neg.mpr C.vγ) (sub_neg.mpr (C.vγ.trans C.γn))
  have hj := div_pos (sub_pos.mpr (C.Kv.trans C.vy)) (sub_pos.mpr (C.iK.trans (C.Kv.trans C.vy)))
  exact mul_lt_mul_of_pos_of_nonneg' (mul_lt_mul_of_pos_of_nonneg' h₁
    (step hv hy C.xk).le hk hj.le) (step C.vγ C.ny C.γn).le hn
    (mul_pos hj (hk.trans (step hv hy C.xk))).le

theorem strict_rate : C.rate C.v < C.rate C.y := by
  apply lt_of_mul_lt_mul_right _ C.ratio_at_v.le
  exact (mul_lt_mul_of_pos_left C.ratio_grows (C.old_pos.trans C.premium.1)).trans_le
    C.three_moves

open SPR.General

/-- The sign windows are applied after inversion when the infinite row is selected. -/
theorem shifted_pair {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
    (h : Relocate.direct d ∨ Relocate.reciprocal d) :
    ∃ B : Layout, B.rate B.v * B.multiplierRatio B.y ≤ B.rate B.y * B.multiplierRatio B.v ∧
      B.rate B.v < B.rate B.y := by
  have hc : Nonempty Layout := h.elim (Relocate.direct_chart R) (Relocate.reciprocal_chart R)
  obtain ⟨B⟩ := hc
  exact ⟨B,B.three_moves,B.strict_rate⟩

end
end SPR.N9.Relocate.Layout
