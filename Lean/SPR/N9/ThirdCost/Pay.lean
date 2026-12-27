import SPR.N9.ThirdCost.Exact

/-!
# The first cost measured against k instead of the later root γ
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
variable (D : Frame)

def earlySum := D.ρ + D.π - D.α - D.τ

theorem earlySum_pos : 0 < D.earlySum := by
  unfold earlySum
  linarith only [D.ατ,D.τa,D.aρ,D.τc,D.cπ]

theorem discount_pos : 0 < D.baseDiscount D.τ := by
  unfold baseDiscount shiftedLead
  exact div_pos (mul_pos (div_pos D.pp D.gp)
    (mul_pos (sub_pos.mpr D.τk) (sub_pos.mpr D.τn)))
    (mul_pos (sub_pos.mpr (D.τx.trans D.xγ)) (sub_pos.mpr (D.τν.trans D.νδ)))

namespace Matches
variable {D} {A : Width115.Axis} {o : ℝ} (h : D.Matches A o)
include h

theorem upper_price :
    D.baseDiscount D.τ * ((D.k - D.τ) + D.pairGap) < D.k - D.τ := by
  have ht := (add_pos_of_pos_of_nonneg (D.αp.trans D.ατ) h.origin).le
  have hc : D.shiftedLead * ((D.k - D.τ + D.pairGap) * (D.n - D.τ)) <
      (D.γ - D.τ) * (D.δ - D.τ) := by
    apply lt_of_mul_lt_mul_left _ A.gp.le
    rw [← mul_assoc,h.amp,h.pair_eq,h.low₃,h.low₄,h.high₃,h.high₄]
    convert A.upper ht using 1 <;> ring
  have hh := mul_pos (sub_pos.mpr (D.τx.trans D.xγ)) (sub_pos.mpr (D.τν.trans D.νδ))
  rw [baseDiscount,div_mul_eq_mul_div,div_lt_iff₀ hh]
  convert mul_lt_mul_of_pos_left hc (sub_pos.mpr D.τk) using 1; ring

theorem lower_product : D.lowProduct < D.pairGap * ((D.k - D.τ) - D.earlySum) := by
  rw [lowProduct,earlySum,h.pair_eq,h.low₁,h.low₃,h.high₁,h.high₂]
  have hh := A.uniform
  unfold Width115.Axis.prod at hh
  unfold Width115.Axis.gap at hh ⊢
  convert hh using 1 <;> ring

theorem priced (hv : D.Live) {P : ℝ} (hc : P * D.mass ≤ D.cash D.τ) :
    P < D.i - D.τ ∧
    P * ((D.k - D.τ) + (D.i - D.τ - D.earlySum)) < (D.i - D.τ) * (D.k - D.τ) := by
  have ha := D.αp.trans D.ατ
  have hm := sub_pos.mpr D.τi
  have he := h.upper_price
  have hk := sub_pos.mpr D.τk
  have hu : D.initial < D.mass * (D.i - D.τ) :=
    mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right D.mass_pos
      ((div_lt_one ha).mpr (sub_lt_self _ D.αp))) hm
  have hp : P < (D.i - D.τ) * D.baseDiscount D.τ := by
    apply lt_of_mul_lt_mul_right _ D.mass_pos.le
    rw [hv.pay_first] at hc
    exact hc.trans_lt ((mul_lt_mul_of_pos_right hu D.discount_pos).trans_eq (by ring))
  have hb : D.baseDiscount D.τ < 1 := by
    apply lt_of_mul_lt_mul_right _ (add_pos hk h.split.1).le
    rw [one_mul]
    exact he.trans (lt_add_of_pos_right _ h.split.1)
  have hh := mul_lt_mul_of_pos_right hp (add_pos hk h.split.1)
  refine ⟨hp.trans (mul_lt_of_lt_one_right hm hb),?_⟩
  rw [show D.i - D.τ - D.earlySum = D.pairGap by unfold earlySum pairGap; ring]
  rw [mul_assoc] at hh
  exact hh.trans (mul_lt_mul_of_pos_left he hm)

end Matches
end
end SPR.N9.Twelve.Frame
