import SPR.N9.ComplementDrop.Cut
import SPR.N9.FifthSpan.Physical

/-!
# The new upper cutoff and its cost at both physical layouts
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open RentDrop
variable (D : Frame)

def chargedRoot := D.ρ + D.π - D.τ + D.τ * D.poleLoad / D.mass

/-- No root or mark later than the two early contacts is used to compute the bounds
apart from the early roots in their measured values and slopes. -/
structure PoleRange (v : ℝ) : Prop where
  charge : D.earlyLoad < D.poleLoad
  cost : D.poleLoad < D.strength
  early : D.chargedRoot < v
  inner : v < D.d
  late : D.d < D.poleMax
  improvement : D.poleMax < D.fifthMax

namespace Live
variable {D} (h : D.Live)
include h

theorem pole_range {v : ℝ} (hc : D.Charged v) (hg : 0 < D.pairGap) (hd : v < D.d) :
    D.PoleRange v := by
  obtain ⟨hp,hq⟩ := h.bound_pole
  have he : D.ρ + D.π < D.α + v := by
    unfold pairGap at hg
    linarith only [hg,hc.earlier]
  have ha : 2 * D.a < v + D.τ := by linarith only [he,D.ατ,D.aρ,D.ab',D.bc,D.cπ]
  have hv := hd.trans hp
  obtain ⟨hb,hw⟩ := h.actual_prices
  have hx : D.poleLoad < D.strength := by
    apply (reduced D.τa D.ab' ha hv hb hw).trans
    have ht := D.τi.trans hc.earlier
    rw [← rewrite_load D.ab' ht,div_lt_iff₀ (sub_pos.mpr ht)]
    exact (hc.ceiling.trans (D.initial_bound hg)).trans
      (mul_lt_mul_of_pos_left (sub_lt_sub_right hc.earlier D.τ) D.strength_pos)
  refine ⟨reduced D.τa D.ab' (by linarith only [ha,hv]) hq hb hw,hx,?_,hd,hp,hq⟩
  have ht := D.αp.trans D.ατ
  have hn : D.τ * D.poleLoad / D.mass < D.τ - D.α := by
    rw [div_lt_iff₀ D.mass_pos]
    apply (mul_lt_mul_of_pos_left hx ht).trans_eq
    unfold strength
    field_simp
  unfold chargedRoot
  linarith only [he,hn]

end Live
end
end SPR.N9.Twelve.Frame

namespace SPR.N9
noncomputable section
open SPR.N8

theorem Pole44.Chart.pole_range (C : Pole44.Chart) (hs : C.row = 6)
    {L : Twin.Pair} (hv : (C.capture hs L).Live) :
    (C.capture hs L).PoleRange C.v :=
  hv.pole_range (C.actual_drop hs hv) (C.single_matches hs L).split.1 C.vd

theorem FreePin.Layout.pole_range (M : FreePin.Layout) {L : Twin.Pair}
    (hv : (M.moved L).Live) :
    (M.moved L).PoleRange (M.v - M.ω) :=
  hv.pole_range (M.actual_drop hv) (M.free_matches L).split.1 (sub_lt_sub_right M.vd _)

end
end SPR.N9
