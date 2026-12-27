import SPR.N9.Origin115.Split

/-!
# Matching the same physical even roots before and after translation
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8
variable (D : Frame)

open Width115

def pairGap := D.α+D.i-D.ρ-D.π
def projected := D.γ-D.τ-D.pairGap

structure Matches (A : Axis) (o : ℝ) : Prop where
  origin : 0 ≤ o
  low₁ : D.α = A.α-o
  low₂ : D.i = A.i-o
  low₃ : D.k = A.k-o
  low₄ : D.n = A.n-o
  high₁ : D.ρ = A.ρ-o
  high₂ : D.π = A.π-o
  high₃ : D.γ = A.γ-o
  high₄ : D.δ = A.δ-o
  amp : A.g*D.shiftedLead = A.p

namespace Matches
variable {D} {A : Axis} {o : ℝ} (h : D.Matches A o)
include h

theorem pair_eq : D.pairGap = A.gap := by
  rw [pairGap,h.low₁,h.low₂,h.high₁,h.high₂,Axis.gap]
  ring

theorem split :
    0 < D.pairGap ∧ D.k+D.pairGap < D.γ := by
  rw [h.pair_eq,h.low₃,h.high₃]
  exact ⟨A.gap_pos,by linarith only [A.room]⟩

theorem spend :
    D.baseDiscount D.τ < D.projected/(D.γ-D.τ) := by
  have hp := add_pos_of_pos_of_nonneg (D.αp.trans D.ατ) h.origin
  have hc := A.strict hp.le
  unfold baseDiscount projected
  have hγ := sub_pos.mpr (D.τx.trans D.xγ)
  have hδ := sub_pos.mpr (D.τν.trans D.νδ)
  rw [mul_comm (D.γ-D.τ),← div_div _ (D.δ-D.τ),div_lt_div_iff_of_pos_right hγ,div_lt_iff₀ hδ]
  apply lt_of_mul_lt_mul_left _ A.gp.le
  rw [← mul_assoc,h.amp,h.pair_eq,h.low₃,h.low₄,h.high₃,h.high₄]
  convert hc using 1 <;> ring

end Matches

end
end SPR.N9.Twelve.Frame
