import SPR.N9.Initial115.First

/-!
# Uniform strict price from the same pair of early contacts
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open Polynomial SPR.N8 SPR.N8.Fourth Filter Topology
variable (D : Frame)

theorem opening_cost (hr : 2*(D.r-D.τ) < D.a-D.τ)
    (hp : (D.a-D.τ)*(D.b-D.τ) < 2*((D.a-D.r)*(D.b-D.r))) :
    2*D.cost D.a+D.cost D.b < D.cost D.r := by
  have ha := sub_pos.mpr D.τa
  have hb := sub_pos.mpr D.τb
  have hc := sub_pos.mpr D.τr
  unfold cost
  field_simp
  linarith only [hp,mul_lt_mul_of_pos_right hr hc]

theorem opening_gain (h : D.Live) (hn : ∀ t, 0 ≤ t → 0 ≤ D.S t)
    (hr : 2*(D.r-D.τ) < D.a-D.τ)
    (hp : (D.a-D.τ)*(D.b-D.τ) < 2*((D.a-D.r)*(D.b-D.r))) :
    D.cost D.a < D.old := by
  linarith only [D.first_budget h hn,D.opening_cost hr hp,
    D.gap_cost D.τa (D.aρ.trans D.ρη),D.gap_cost D.τb D.bc]

/-- Normalization loss caused by the two different first roots. -/
def displacement (t : ℝ) := D.τ*(t-D.α)/((D.τ-D.α)*t)

theorem displacement_gain (hp : D.cost D.a < D.old) {t : ℝ} (ht : D.a ≤ t) :
    1+(D.τ-D.α)/(D.a-D.τ) < D.displacement t := by
  have hτ := D.αp.trans D.ατ
  have ha := sub_pos.mpr D.τa
  have hf := sub_pos.mpr D.ατ
  have ht' := (hτ.trans D.τa).trans_le ht
  unfold old cost at hp
  field_simp at hp
  have hg : (D.τ-D.α)*t < D.τ*(t-D.τ) := by
    linarith only [hp,mul_le_mul_of_nonneg_right ht D.αp.le]
  unfold displacement
  field_simp
  linarith only [mul_lt_mul_of_pos_right hp (sub_pos.mpr (D.τa.trans_le ht)),
    mul_lt_mul_of_pos_left hg hf]

end
end SPR.N9.Twelve.Frame
