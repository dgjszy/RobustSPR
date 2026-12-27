import SPR.N9.ThirdCost.Pay
import SPR.N9.ThirdCost.Scalar

/-!
# A common price for the first mark and the measured second pole

The geometric hypotheses come from a single chart, including the
third lower root and the very same value of the fifth charge.
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
variable {D : Frame} (F : D.Fifth)

theorem price_bound {A : Width115.Axis} {o P K U : ℝ}
    (hm : D.Matches A o) (hv : D.Live) (b : F.Budget)
    (hg : D.k < D.h) (hp : D.earlySum < P) (hc : P * D.mass ≤ D.cash D.τ)
    (hk : 0 < K) (he : K ≤ F.headFloor) (hu : D.d < U) :
    (U - D.τ - D.earlySum) * (P * (1 - D.mass * P / (4 * K * (U - D.τ)))) <
      (U - D.τ) * (U - D.τ - P) := by
  have hx := F.fraction_increases F.vd hu
  have hn := (mul_le_mul_of_nonneg_right he (sq_nonneg (F.fraction D.k))).trans_lt
    ((F.retain_square hv b hg).trans (mul_lt_mul_of_pos_left hx D.mass_pos))
  obtain ⟨h₁,h₂⟩ := hm.priced hv hc
  apply ThirdCost.cutoff D.earlySum_pos hp h₁ (sub_lt_sub_right (F.iu.trans F.uv) _)
    (sub_lt_sub_right (F.vb.trans D.βk) _) (sub_lt_sub_right (F.vd.trans hu) _) hk D.mass_pos h₂
  simp only [sub_sub_sub_cancel_right]
  exact hn

end
end SPR.N9.Twelve.Frame.Fifth
