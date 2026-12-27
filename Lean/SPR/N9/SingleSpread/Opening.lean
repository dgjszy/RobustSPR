import SPR.N9.SingleFifth.Bound

/-!
# The remaining cubic coefficient bounds the fifth shift

Here δ denotes the terminal even pole, and ν the preceding odd pole.
They are distinct even when a leading width vanishes.
-/
noncomputable section
namespace SPR.N9.SingleScale.Layout

def barrier (t : Layout) := t.x - (t.δ - t.ν + t.s - t.η)

theorem barrier_lt (t : Layout) : t.barrier < t.x := by
  rw [barrier]
  linarith only [t.nd,t.es]

end SPR.N9.SingleScale.Layout

namespace SPR.N9.SingleSpread
open SingleScale SingleChord SingleFifth SPR.N8
variable (C : Pole44.Chart) (hs : C.row = 6)
include hs

theorem gap :
    C.β + C.ν - C.δ < C.u + C.oddGap := by
  obtain ⟨L,_,_⟩ := C.real_live hs
  have hn := sub_pos.mpr (C.τw.trans C.wN)
  have ht := mul_le_of_le_one_left hn.le (theta C)
  have he : C.ν - C.τ + (C.β - C.u - C.oddGap) ≤ C.oddScale * (C.N - C.τ) :=
    (Room115.odd_single C hs L).first_budget.bottom
  linarith only [C.Nδ,ht,he]

theorem room :
    let t := readout C
    t.barrier + shift C * t.v < t.u := by
  have hw := sub_pos.mpr C.τw
  have hr : shift C * (readout C).v < moved C := by
    have hv := vp C
    change -C.ε / C.v * ((C.v - C.τ) / (C.w - C.τ)) < -C.ε / (C.w - C.τ)
    field_simp
    linarith only [mul_pos (neg_pos.mpr C.ordered) C.τp]
  apply lt_trans (add_lt_add_right hr (readout C).barrier)
  have he := gap C hs
  unfold Pole44.Chart.oddGap at he
  change rel C C.x - (rel C C.δ - rel C C.ν + rel C C.s - rel C C.η) + moved C < rel C C.u
  simp only [rel,moved]
  field_simp
  linarith only [C.xβ,he,C.ξs]

end SPR.N9.SingleSpread
end
