import SPR.N9.ChordCost.First

/-!
# The third charge is zero in the other physical ordering
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 SPR.N9.Chord12
variable (D : Frame)

namespace Live
variable {D} (h : D.Live)
include h

theorem high_z (hg : D.m < D.γ ∨ D.z = D.ν) :
    D.unitCost * D.late D.z < test D.L D.m D.z := by
  have hi := D.id'.trans (D.dx.trans D.xz)
  have ha := D.ατ.trans (D.τi.trans hi)
  have hn := D.zm.trans D.mn
  have hf : D.low D.z < 0 := mul_neg_of_pos_of_neg
    (mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hi)) (sub_pos.mpr D.kz)) (sub_neg.mpr hn)
  rcases hg with hm|hz
  · exact D.over_cost hf (D.ax.trans D.xz).ne' (D.bx.trans D.xz).ne' D.zm (D.zm.trans hm)
      ha D.early_min.late h.mark_z
  have hp : 0 < D.P D.z := by
    rw [hz,h.upper,show D.odd D.ν = 0 by simp [odd],mul_zero,add_zero]
    exact mul_pos_of_neg_of_neg D.weak_ν D.high_ν
  have hl : D.late D.z = 0 := by simp [hz,late,price]
  rw [hl,mul_zero]
  unfold P at hp
  exact mul_pos (sub_pos.mpr D.zm) (pos_of_mul_pos_left (pos_of_mul_pos_left
    (pos_of_mul_pos_left hp (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))

omit h in
theorem convex_z (hg : D.m < D.γ ∨ D.z = D.ν) : 0 ≤ bend D.τ D.x D.z D.late := by
  rcases hg with hm|hz
  · exact blend D.αp D.ατ D.τx D.xz D.zm D.mn hm
      (D.γν.trans (D.νδ.trans D.δn)) (hm.trans D.γν) (D.νδ.trans D.δn)
      D.mj (D.jδ.trans D.δn) (D.mj.trans D.jδ) D.δn
  have hν := hz ▸ D.zm
  rw [hz]
  exact at_root D.αp D.ατ D.τx D.xγ D.γν hν D.mj D.jδ D.δn

/-- A single shifted bound for both third readings. No hypothesis on α+τ. -/
theorem strong_centre (hg : D.m < D.γ ∨ D.z = D.ν) :
    D.τ+D.x+D.z-D.m < 2*D.L.m :=
  Chord12.center D.τx D.xz D.unit_pos (convex_z hg) h.high_first h.low_middle (h.high_z hg)
end Live

end
end SPR.N9.Twelve.Frame
