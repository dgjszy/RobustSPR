import SPR.N9.RentDrop.Load
import SPR.N9.Ratio115.Window

/-!
# Eliminating the fifth position by the observed drop between a and b

Only the readings up to the second true even band remain. No upper
bound on the distant roots occurs in the resulting test.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open RentDrop
variable (D : Frame)

def strength := D.mass * ((D.τ - D.α) / D.τ)
def dropRatio := Real.sqrt (D.entryA / D.entry)
def cutoff := cut D.a D.b D.dropRatio
def requested := load D.τ D.a D.b D.entryA D.entry D.cutoff

theorem strength_pos : 0 < D.strength :=
  mul_pos D.mass_pos (div_pos (sub_pos.mpr D.ατ) (D.αp.trans D.ατ))

theorem initial_bound (hg : 0 < D.pairGap) : D.startBound < D.initial := by
  have hh : D.projected < D.γ - D.τ := sub_lt_self _ hg
  exact mul_lt_of_lt_one_right D.initial_pos
    ((div_lt_one (sub_pos.mpr (D.τx.trans D.xγ))).mpr hh)

/-- The cap is the unique positive ratio cutoff above the third mark. -/
structure EarlyTest : Prop where
  step : 1 < D.dropRatio
  length : D.ρ + D.π < D.τ + D.cutoff
  cost : D.requested < D.strength

namespace Live
variable {D} (h : D.Live)
include h

theorem actual_prices : 0 < D.entry ∧ D.entry < D.entryA := by
  rw [entry,← h.pay_b,← h.pay_a]
  exact ⟨D.cash_pos D.bd',(D.bridge D.bd' le_rfl).right⟩

theorem rising : 1 < D.dropRatio := by
  have hh := (one_lt_div h.actual_prices.1).mpr h.actual_prices.2
  simpa only [Real.sqrt_one] using! Real.sqrt_lt_sqrt zero_le_one hh

theorem cap_at {v : ℝ} (hc : D.Charged v) : v < D.cutoff := by
  have hv := D.bc.trans (D.cπ.trans (D.πi.trans hc.earlier))
  have hr := RentDrop.pos D.ab' hv
  have hd : half D.a D.b D.h < 1 := sub_lt_self _
    (div_pos (sub_pos.mpr D.ab') (mul_pos zero_lt_two (sub_pos.mpr (D.ab'.trans D.bh'))))
  have hu := hc.half_gap.trans (mul_lt_of_lt_one_right
    (mul_pos h.actual_prices.1 (pow_pos hr 2)) hd)
  apply under hv h.rising
  rw [dropRatio,Real.sqrt_lt (div_nonneg (h.actual_prices.1.trans h.actual_prices.2).le
    h.actual_prices.1.le) hr.le, div_lt_iff₀ h.actual_prices.1, mul_comm]
  exact hu

theorem early_test {v : ℝ} (hc : D.Charged v) (hg : 0 < D.pairGap) : D.EarlyTest := by
  have ht := h.cap_at hc
  have he : D.ρ + D.π < D.τ + v := by
    unfold pairGap at hg
    linarith only [hg,hc.earlier,D.ατ]
  have ha : 2 * D.a < v + D.τ := by linarith only [he,D.aρ,D.ab',D.bc,D.cπ]
  refine ⟨h.rising,he.trans (add_lt_add_right ht _),?_⟩
  have hu := h.actual_prices
  apply (reduced D.τa D.ab' ha ht hu.1 hu.2).trans
  have hv := D.τi.trans hc.earlier
  rw [← rewrite_load D.ab' hv, div_lt_iff₀ (sub_pos.mpr hv)]
  exact (hc.ceiling.trans (D.initial_bound hg)).trans
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hc.earlier D.τ) D.strength_pos)

end Live
end
end SPR.N9.Twelve.Frame
