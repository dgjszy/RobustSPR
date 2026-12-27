import SPR.N8.Return12.Tangent
import SPR.N8.Return12.Clear
import SPR.N8.Return12.Loss

/-!
# The strict lower price forced by the late observations
-/

namespace SPR.N8.Return12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

open Frame

theorem normalized (p : Bool) :
    RateTables12.expression p R.Z R.e R.b R.t R.σ R.T =
      R.scale * R.loss (R.target p) := by
  have h₀ : (if p then 3 else 2 + R.e * R.Z) = 2 * R.target p := by
    cases p <;> simp [target] <;> ring
  change 2 * R.A * R.I * (R.X * R.N - R.V) * R.B +
      2 * R.A₀ * R.V * R.b * R.X * (R.N - R.I * R.σ) * (R.B - (R.I - 1) * R.N * R.T) -
      (if p then 3 else 2 + R.e * R.Z) * R.A₀ * R.I * (R.X * R.N - R.V * R.T * R.σ) *
        (R.B + R.V * R.b * R.Z * R.T) = _
  rw [h₀, H.AI, H.BI, H.I₀, H.VI, mul_assoc _ R.b R.Z, H.bZ, H.bI, scale, loss, H.UI, H.NI, σ]
  ring

/-- Both τ inequalities and the two coupled late observations suffice for
the strict price, including the equality case between the two targets. -/
theorem rate : min (3 / 2) (1 + R.e * R.Z / 2) < R.P := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp h
  obtain ⟨p, hp⟩ := (H.limits h₂).alternative H.tp.le H.σp.le H.σ1 H.Tp.le H.T1
  have ht : R.P ≤ R.target p := by
    cases p
    · exact h₂
    · exact h₁
  rw [H.normalized p] at hp
  exact (mul_neg_of_pos_of_neg H.scale_pos (H.loss_negative ht)).not_ge hp

end Valid

end
end SPR.N8.Return12
