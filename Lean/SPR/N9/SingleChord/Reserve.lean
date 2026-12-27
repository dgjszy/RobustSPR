import SPR.N9.SingleChord.Gap

/-!
# Carry the odd width through the translation

The same ordinate N enters the fourth and fifth estimates. We keep
its coefficient ratio as well as its exact position.
-/
noncomputable section
namespace SPR.N9.SingleChord
open SingleScale SPR.N8
variable (C : Pole44.Chart)

def moved := -C.ε / (C.w - C.τ)
def kept := C.oddGap / (C.w - C.τ)

theorem shifted (hs : C.row = 6) (L : Twin.Pair) :
    (readout C).rebate < kept C ∧ moved C < (readout C).offset := by
  have hw := sub_pos.mpr C.τw
  have hp : 0 < moved C := div_pos (neg_pos.mpr C.ordered) hw
  have hi : kept C = rel C C.ξ - (readout C).η - moved C := by
    change C.oddGap / (C.w - C.τ) = rel C C.ξ - rel C C.η - moved C
    rw [diff,moved,← sub_div,Pole44.Chart.oddGap]
    ring
  rw [hi]
  apply (readout C).gap hp ((fourth C).symm.trans_lt (rel_mono C C.wξ)) (rel_mono C C.ξs)
  change moved C * (rel C C.ξ + rel C C.u - rel C C.η) <
    (rel C C.ξ - rel C C.η) * (rel C C.u - rel C C.η)
  simp only [moved,rel]
  field_simp
  linarith only [gap_bound C hs L,mul_pos (neg_pos.mpr C.ordered) C.τp]

theorem room (hs : C.row = 6) (L : Twin.Pair) :
    (readout C).u + (readout C).rebate < (readout C).β := by
  apply (add_lt_add_right (shifted C hs L).1 (readout C).u).trans
  change rel C C.u + kept C < rel C C.β
  rw [rel,kept,rel,← add_div,div_lt_div_iff_of_pos_right (sub_pos.mpr C.τw)]
  linarith only [C.odd_open.2]

theorem opening (hs : C.row = 6) (L : Twin.Pair) :
    let t := readout C
    (t.u + t.rebate) * (C.oddScale * rel C C.N) < t.β * t.ν := by
  have hp := sub_pos.mpr C.τw
  have hn := sub_pos.mpr (C.τw.trans C.wN)
  refine (mul_lt_mul_of_pos_right (add_lt_add_right (shifted C hs L).1 (readout C).u)
    (mul_pos C.oddScale_pos (div_pos hn hp))).trans ?_
  change (rel C C.u + kept C) * (C.oddScale * rel C C.N) < rel C C.β * rel C C.ν
  simp only [rel,kept]
  field_simp
  linarith only [reserve C hs L]

end SPR.N9.SingleChord
end
