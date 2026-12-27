import SPR.N9.ThreeMoves.Entry

/-!
# The two strict orderings and the common first contact
-/
namespace SPR.N9.Relocate.Layout
noncomputable section

open Polynomial Bands Ratio Shift Terminal Filter Set Topology
open Terminal.Frame
variable (C : Layout)

theorem split_gate {g e l m : ℝ} (hg : 0 < g) (he : 0 < e)
    (hl : C.α < l) (hm : l < m) (ha : m < C.a) (hp : min C.r C.ρ ≤ m)
    (hm' : C.cutPoint = m) (ht : C.midCut = (l + m) / 2)
    (sl : C.second l = 0) (sm : C.second m = 0)
    (bl : 0 < C.base.eval l) (bm : 0 < C.base.eval m) :
    Nonempty (C.newGate g e) := by
  have hli : l < C.midCut := by linarith only [ht,hm]
  have hmi : C.midCut < m := by linarith only [ht,hm]
  have hη : m < C.η := hm' ▸ C.cut_η
  have hlp := (C.origin.trans C.ωα).trans hl
  apply C.near_pair hl hm ha hp
  · exact C.transfer_early (s := true) hg he hlp.le (hm.trans (hη.trans C.ηi))
      sl (.inl ⟨hli.le,C.mid_le⟩)
      (C.early_pair (hmi.trans hη) he he hlp.le hli sl bl)
  exact C.transfer_early (s := false) hg he (hlp.trans hm).le (hη.trans C.ηi)
    sm (.inr ⟨hm'.le,hmi.le⟩) (C.mid_pair C.mid_pos he he hmi hη sm bm)

theorem moved_gate {g e : ℝ} (hg : 0 < g) (he : 0 < e) :
    Nonempty (C.newGate g e) := by
  rcases lt_trichotomy C.z C.ρ with h|h|h
  · exact C.split_gate hg he C.αz h (C.ρc.trans C.ca) (min_le_right _ _)
      (max_eq_right h.le) rfl C.second_z C.second_ρ C.old_z C.signρ
  · exact C.same_gate hg he h
  exact C.split_gate hg he C.αρ h (C.zr.trans C.ra) ((min_le_right _ _).trans h.le)
    (max_eq_left h.le) (by unfold midCut; rw [add_comm]) C.second_ρ C.second_z C.signρ C.old_z

end
end SPR.N9.Relocate.Layout
