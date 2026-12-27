import SPR.N9.LongPair.Slope

/-!
# The same four prices in the physical unshifted chart
-/
namespace SPR.N9.LongPair
noncomputable section

open Terminal Bands Ratio Shift

namespace Chart
variable (C : Chart)

theorem gateway_exists : Nonempty (Gateway C.Lp false C.α C.r C.start C.ξ) := by
  cases e : C.opening with
  | moved a b => exact C.new_gateway a b (by simp [start,e])
  | early a b =>
    have he : C.start = C.ρ := by simp [start,e]
    rw [C.unmoved he,he]
    have ha := C.R.joint_sign a.live
    have hb := C.R.joint_sign b.live
    rw [a.cell] at ha
    rw [b.cell] at hb
    have hr := a.right 1 (by decide) (by rw [C.degree]; decide)
    have ht := b.left 1 (by decide) (by decide)
    exact ⟨⟨a.x,a.x,b.x,_,_,a.after false false 0 (by decide) (by decide),
      le_rfl,hr.trans ht,b.before false true 0 (by decide) (by decide),
      C.ρη.le,C.ηξ,ht,C.ρη,ha,ha,hb,joint_root C.R.ref false true 0,joint_root C.R.ref true false 0⟩⟩
  | late a b =>
    have he : C.start = C.ρ := by simp [start,e]
    rw [C.unmoved he,he]
    have ha := C.R.joint_sign a.live
    have hb := C.R.joint_sign b.live
    rw [a.cell] at ha
    rw [b.cell] at hb
    have hl := a.after true false 0 (by decide) (by decide)
    have hc := (a.right 2 (by decide) (by rw [C.degree]; decide)).trans
      (b.left 2 (by decide) (by decide))
    exact ⟨⟨_,_,a.x,b.x,b.x,C.αρ,C.ρη.le,hl,hc,le_rfl,
      b.before true true 0 (by decide) (by decide),
      a.left 1 (by decide) (by decide),C.ρη.trans (hl.trans hc),
      joint_root C.R.ref false true 0,joint_root C.R.ref true false 0,ha,hb,hb⟩⟩

def gate := C.gateway_exists.some
abbrev a := C.gate.z
abbrev b := C.gate.a
abbrev t₀ := C.gate.e

end Chart

end
end SPR.N9.LongPair
