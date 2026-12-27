import SPR.N9.RightPair.Normalize

/-!
# One secant and one derivative suffice for both companion fees
-/
namespace SPR.N9.TwinFee
noncomputable section

/-- B is the distance to the last true root at the higher node.
K and J price a derivative and a secant, respectively. -/
def toll (w B K J Δ : ℝ) := 1 + w * J + B * (K + w * ((J - K) / Δ))

theorem toll_exact {s w B K J Δ : ℝ} (h : 0 < Δ) (he : s + w = Δ) :
    Δ * toll w B K J Δ =
    s * (1 + B * K) + w * (B * J + (1 + Δ * J)) := by
  unfold toll
  field_simp
  linear_combination -(1 + B * K) * he

/-- Cancellation of the pole at Y. -/
theorem paid {u U Δ a w h B P Q : ℝ} (hu : 0 < u) (hU : 0 < U) (hd : 0 < Δ)
    (hx : U = u + Δ) (ha : h + a = u + w) :
    u * U * toll w B (1 / U + P) (1 / u + U / u * Q) Δ =
      (h + a) * U + w * U^2 * Q +
        B * ((h + a) * (1 + U * P) + w * U^2 * ((Q - P) / Δ)) := by
  unfold toll
  rw [ha]
  field_simp
  rw [hx]
  ring

end
end SPR.N9.TwinFee
