import SPR.N9.SingleChord.Charge
import SPR.N9.Room115.Physical

/-!
# The odd width in the fourth contact

Cancel the two terms involving J₁ before making any comparison.
-/
noncomputable section
namespace SPR.N9.SingleChord
open SingleScale SPR.N8
variable (C : Pole44.Chart)

theorem cancel_odd :
    C.rows.U / (C.ξ - C.w) =
      (1 + (-C.ε) / C.w) * C.oddScale * (C.u - C.w) * (C.N - C.w) /
        ((C.β - C.w) * (C.ν - C.w)) := by
  change (C.place.H C.w + C.odd C.w) /
    (C.gain true * (C.β - C.w) * (C.ν - C.w)) / (C.ξ - C.w) = _
  rw [C.readH,Pole44.Chart.odd,C.evalW,C.evalJ0,C.evalJ1,
    Pole44.Chart.oddScale,Pole44.Chart.gain,Lower44.cubic]
  have hw := C.τp.trans C.τw
  have hx := sub_pos.mpr C.wξ
  have hb := sub_pos.mpr C.wβ
  have hn := sub_pos.mpr C.wν
  have hl := C.lp false true
  have hh := C.cp true
  field_simp
  ring

theorem gap_bound (hs : C.row = 6) (L : Twin.Pair) :
    (-C.ε) * (C.ξ + C.u - C.η) < (C.ξ - C.η) * (C.u - C.η) := by
  have h : (-C.ε) * (C.η - C.ε) < (C.ε + C.ξ - C.η) * (C.u - C.ξ + (C.ε + C.ξ - C.η)) :=
    (Room115.odd_single C hs L).first_budget.shift
  linarith only [h]

theorem reserve (hs : C.row = 6) (L : Twin.Pair) :
    C.oddScale * ((C.u + C.oddGap - C.τ) * (C.N - C.τ)) < (C.β - C.τ) * (C.ν - C.τ) :=
  (Room115.odd_single C hs L).first_budget.top

end SPR.N9.SingleChord
end
