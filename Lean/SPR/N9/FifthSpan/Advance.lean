import SPR.N9.FifthSpan.Price

/-!
# The even width at any position between the second and third lower roots

The gain in the first pair can be moved from the second root to the fifth mark.
The improvement is a positive product, since the same gap fits above k.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

variable (D : Frame)

def surplusAt (t : ℝ) := D.α + t - D.ρ - D.π

def lowProduct := (D.ρ - D.α) * (D.π - D.α)

theorem lowProduct_pos : 0 < D.lowProduct :=
  mul_pos (sub_pos.mpr (D.ατ.trans (D.τa.trans D.aρ)))
    (sub_pos.mpr (D.ατ.trans (D.τc.trans D.cπ)))

namespace Matches
variable {D} {A : Width115.Axis} {o : ℝ} (h : D.Matches A o)
include h

theorem at_root : D.lowProduct < D.pairGap * (D.γ - D.i) := by
  rw [lowProduct,h.pair_eq,h.low₁,h.low₂,h.high₁,h.high₂,h.high₃]
  simp only [sub_sub_sub_cancel_right]
  exact sub_pos.mp A.rest_pos

theorem advance {t : ℝ} (hi : D.i < t) (hk : t < D.k) :
    D.lowProduct < D.surplusAt t * (D.γ - t) := by
  have hp : 0 < D.γ - t - D.pairGap := by linarith only [h.split.2,hk]
  apply h.at_root.trans
  have he : D.surplusAt t = D.pairGap + (t - D.i) := by unfold pairGap surplusAt; ring
  rw [he]
  linarith only [mul_pos (sub_pos.mpr hi) hp]

theorem at_fifth (F : D.Fifth) :
    0 < D.surplusAt F.v ∧ D.lowProduct < D.surplusAt F.v * (D.γ - F.v) := by
  have hd := h.advance (F.iu.trans F.uv) (F.vb.trans D.βk)
  exact ⟨pos_of_mul_pos_left (D.lowProduct_pos.trans hd) (sub_pos.mpr (F.vx.trans D.xγ)).le,hd⟩

end Matches

/-- A bound from the early contacts, independent of the first lower root. -/
def paidDistance := D.τ * D.earlyLoad / D.mass

theorem paid_lt (h : D.EarlyRates) : D.paidDistance < D.τ - D.α := by
  have ht := D.αp.trans D.ατ
  rw [paidDistance, div_lt_iff₀ D.mass_pos]
  have he := mul_lt_mul_of_pos_left h.bill ht
  unfold strength at he
  apply he.trans_eq
  field_simp

end
end SPR.N9.Twelve.Frame
