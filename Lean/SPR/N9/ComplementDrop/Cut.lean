import SPR.N9.ComplementDrop.Dominates
import SPR.N9.ComplementDrop.Read

/-!
# A cutoff for the second odd pole, strictly earlier than the previous fifth bound
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open RentDrop SlopeDrop
variable (D : Frame)

def strictRatio := SlopeDrop.radius D.dropRatio (D.axisRate D.a) (D.axisRate D.b)
def poleMax := cut D.a D.b D.strictRatio
def poleLoad := load D.τ D.a D.b D.entryA D.entry D.poleMax

namespace Live
variable {D} (h : D.Live)
include h

theorem improves : D.measuredRatio < D.strictRatio := by
  obtain ⟨t,hb,ht⟩ := exists_between D.bd'
  exact dominates (h.measured hb ht)
    (space (zero_lt_one.trans h.rising) (pos D.ab' hb) (h.complement hb ht.le)) h.rising

theorem bound_pole : D.d < D.poleMax ∧ D.poleMax < D.fifthMax := by
  have hr := zero_lt_one.trans h.rising
  have hp := pos D.ab' D.bd'
  have hs := space hr hp (h.complement D.bd' le_rfl)
  have hx : D.dropRatio < ratio D.a D.b D.d := by
    have hn := hs.right
    unfold SlopeDrop.after at hn
    have hf : 0 < 2 * (ratio D.a D.b D.d - 1) - D.axisRate D.b :=
      (h.complement D.bd' le_rfl).last
    linarith only [hn,hf]
  have ht : 1 < D.measuredRatio := h.rising.trans_le (le_max_left ..)
  refine ⟨under D.bd' (ht.trans h.improves) (hs.below hr hx),?_⟩
  exact add_lt_add_right (div_lt_div_of_pos_left (sub_pos.mpr D.ab') (sub_pos.mpr ht)
    (sub_lt_sub_right h.improves 1)) _

end Live
end
end SPR.N9.Twelve.Frame
