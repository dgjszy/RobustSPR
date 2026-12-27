import SPR.N9.FifthSpan.Advance

/-!
# Replacing the first true lower root and the fifth mark together

The lower bound on the first distance is calculated from the two
upper contacts, with both of their measured derivatives.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

variable (D : Frame)

def shortDistance := max 0 D.paidDistance

def shortProduct :=
  (D.ρ - D.τ + D.shortDistance) * (D.π - D.τ + D.shortDistance)

def shortGain := D.fifthMax + D.τ - D.ρ - D.π - D.shortDistance

theorem short_lt (h : D.EarlyRates) : D.shortDistance < D.τ - D.α :=
  max_lt (sub_pos.mpr D.ατ) (D.paid_lt h)

theorem short_product (h : D.EarlyRates) : D.shortProduct < D.lowProduct := by
  have he := D.short_lt h
  apply mul_lt_mul (by linarith only [he] : D.ρ - D.τ + D.shortDistance < D.ρ - D.α)
    (by linarith only [he] : D.π - D.τ + D.shortDistance ≤ D.π - D.α)
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (D.τc.trans D.cπ)) (le_max_left ..)
  exact (sub_pos.mpr (D.ατ.trans (D.τa.trans D.aρ))).le

theorem short_gain (h : D.EarlyRates) {v : ℝ} (hv : v < D.fifthMax) :
    D.surplusAt v < D.shortGain := by
  unfold shortGain surplusAt
  linarith only [hv,D.short_lt h]

namespace Fifth
variable {D} (F : D.Fifth)

theorem advance_bill {A : Width115.Axis} {o : ℝ} (hm : D.Matches A o) (he : D.EarlyRates)
    (hv : F.v < D.fifthMax) {K J : ℝ} (hj : 0 < J)
    (hp : J * (D.γ - D.τ) < K * (F.v - D.τ)) :
    J * D.shortProduct < (K - J) * (D.fifthMax - D.τ) * D.shortGain := by
  obtain ⟨hs,ht⟩ := hm.at_fifth F
  have hh := D.short_gain he hv
  have hg := sub_pos.mpr (F.vx.trans D.xγ)
  have hd : J * (D.γ - F.v) < (K - J) * (F.v - D.τ) := by linarith only [hp]
  have hk := pos_of_mul_pos_left ((mul_pos hj hg).trans hd) (sub_pos.mpr F.tv).le
  have hy := hd.trans (mul_lt_mul_of_pos_left (sub_lt_sub_right hv D.τ) hk)
  apply (mul_lt_mul_of_pos_left ((D.short_product he).trans ht) hj).trans
  rw [mul_left_comm,mul_comm (D.surplusAt F.v)]
  exact mul_lt_mul hy hh.le hs ((mul_pos hj hg).trans hy).le

end Fifth
end
end SPR.N9.Twelve.Frame
