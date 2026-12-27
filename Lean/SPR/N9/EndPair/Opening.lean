import SPR.N9.EndPair.Slope

/-!
# Four strict intervals in each of the three charts
-/
namespace SPR.N9.EndPair.Chart
noncomputable section

open Polynomial Bands Normal SPR.General.RadiusBound SPR.N8.View
variable (C : Chart)

open Terminal
theorem entrances : Nonempty (Gateway C.Lp false C.α C.r C.start C.ξ) := by
  have ha := C.pin_sign 9 (C.tp _ (by decide))
  have hb := C.pin_sign 8 (C.tp _ (by decide))
  cases ht : C.late
  · have hr : C.start = C.ρ := by simp [start,ht]
    rw [C.unmoved hr,hr]
    rw [ht] at ha hb
    have hn := C.after 9 false false 0 (by decide) (by rw [ht]; decide) (by rw [ht]; decide)
    have hx := C.right 9 1 (by decide) (by decide) (by rw [ht]; decide) (by decide)
    have hc := C.left 8 1 (by decide) (by rw [ht]; decide) (by decide)
    have hd := C.before 8 false true 0 (by decide) (by rw [ht]; decide) (by rw [ht]; decide)
      (by decide)
    exact ⟨⟨_,_,_,_,_,hn,le_rfl,hx.trans hc,hd,C.ρη.le,C.ηξ,hc,C.ρη,ha,ha,hb,
      C.band_sign false true 0 (by decide),C.band_sign true false 0 (by decide)⟩⟩
  · have hr : C.start = C.ρ := by simp [start,ht]
    rw [C.unmoved hr,hr]
    rw [ht] at ha hb
    have hn := C.after 9 true false 0 (by decide) (by rw [ht]; decide) (by rw [ht]; decide)
    have hx := C.left 9 1 (by decide) (by rw [ht]; decide) (by decide)
    have hc := C.before 8 true true 0 (by decide) (by rw [ht]; decide) (by rw [ht]; decide)
      (by decide)
    have hd : C.x 9 < C.x 8 :=
      (inv_lt_inv₀ (C.tp 9 (by decide)) (C.tp 8 (by decide))).mpr (C.M.strict (by decide))
    exact ⟨⟨_,_,_,_,_,C.αρ,C.ρη.le,hn,hd,le_rfl,hc,hx,C.ρη.trans (hn.trans hd),
      C.band_sign false true 0 (by decide),C.band_sign true false 0 (by decide),ha,hb,hb⟩⟩
  exact C.new_gateway ht

def door := C.entrances.some
abbrev a := C.door.z
abbrev b := C.door.a
abbrev gate := C.door.e
abbrev stop₁ := C.door.z₀
abbrev stop₃ := C.door.e₀

theorem αa : C.α < C.a := C.door.left
theorem ab : C.a < C.b := C.door.za
theorem bg : C.b < C.gate := C.door.right
theorem gateξ : C.gate < C.ξ := C.door.ex
theorem rb : C.r < C.b := C.door.ra
theorem ρgate : C.start < C.gate := C.door.re

end
end SPR.N9.EndPair.Chart
