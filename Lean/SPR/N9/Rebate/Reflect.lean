import SPR.N9.Summit.Height

/-!
# Exact action of reversal on the common projective chart
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

theorem xdp : 0 < L.x L.d := zero_lt_one.trans L.x1d
theorem xBp : 0 < L.x L.B := L.xdp.trans L.xdB
theorem xhp : 0 < L.x L.h := L.xBp.trans L.xBh
theorem xγp : 0 < L.x L.γ := L.xhp.trans L.xhγ
theorem xWp : 0 < L.x L.W₄ := L.x_pos L.aW₄ L.W₄q

theorem flip_scale : L.flip.scale * (L.a / L.q) = L.raw L.γ := by
  have e := L.flip.x_A
  rw [L.flip.x_eq] at e
  change L.flip.scale * L.flip.raw L.γ⁻¹ = 1 at e
  have hp := L.bp.trans L.bγ
  have hr := L.y_pos (L.ab.trans L.bγ) L.γq
  rw [L.y_flip hp,← mul_div_assoc,div_eq_iff hr.ne',one_mul] at e
  exact e

theorem x_flip {t : ℝ} (hp : 0 < t) : L.flip.x t⁻¹ = L.x L.γ / L.x t := by
  rw [L.flip.x_eq,L.y_flip hp,← mul_div_assoc,L.flip_scale,L.x_eq,L.x_eq,
    mul_div_mul_left _ _ L.scale_pos.ne']

/-- The last upper odd root becomes the first upper even root. -/
theorem flip_radius (g : L.preferred) :
    L.flip.x L.flip.ρ ≤ (2 * (1 / L.x L.h) - 1) / (1 / L.x L.γ) := by
  change L.flip.x L.W₄⁻¹ ≤ _
  rw [L.x_flip (L.ap.trans L.aW₄),div_le_div_iff₀ L.xWp (one_div_pos.mpr L.xγp),
    mul_one_div,div_self L.xγp.ne']
  have k : 1 / L.x L.W₄ ≤ 2 * (1 / L.x L.h) - 1 := by linarith only [L.height g]
  exact (div_le_iff₀ L.xWp).mp k

end
end SPR.N9.Residues.Row
