import SPR.N9.Units.Pin
import SPR.N9.Normal.Chords
import SPR.N9.Opposed.Square
import SPR.N8.Five.Signs
import SPR.N9.Minor.Opposite

/-!
# Seven genuine marks from the same regular chart
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal

structure Frame where
  D : Data
  ok : D.Valid
  weak : ∀ e, (D.P e).coeff 4 = 1
  monic : (D.A true false).coeff 4 = 1
  a₁ : Pin D 2 false
  a₂ : Pin D 2 true
  b₁ : Pin D 3 false
  b₂ : Pin D 3 true
  c₁ : Pin D 4 false
  c₂ : Pin D 4 true
  last : Pin D 8 false
  step : b₁.t = a₁.t + 1

theorem choose {D : Data} (V : D.Valid)
    (b : Pin D 2 false) (u : Pin D 2 true) (v : Pin D 3 false)
    (f : Pin D 3 true) (g : Pin D 4 false) (w : Pin D 4 true) (q : Pin D 8 false) :
    Nonempty Frame := by
  have hp := (b.right 3 (by decide) (by decide)).trans (v.left 3 (by decide) (by decide))
  obtain ⟨M,he,h₁,h₂⟩ := Units.Change.choose V (sub_pos.mpr hp)
  refine ⟨⟨M.move D,M.valid _ V,h₁,h₂,M.pin b,M.pin u,M.pin v,M.pin f,M.pin g,
    M.pin w,M.pin q,?_⟩⟩
  change v.t / M.h = b.t / M.h + 1
  have hh := M.hp
  field_simp
  linarith only [he]

namespace Frame

variable (L : Frame)

abbrev b := L.a₁.t
abbrev u := L.a₂.t
abbrev v := L.b₁.t
abbrev f := L.b₂.t
abbrev g := L.c₁.t
abbrev w := L.c₂.t
abbrev q := L.last.t

abbrev r := L.D.w 1
abbrev c := L.D.w 2
abbrev s := L.D.w 3
abbrev d := L.D.w 4
abbrev h := L.D.w 5
abbrev j := L.D.w 6
abbrev l := L.D.w 7
abbrev z := L.D.w 8
abbrev α := L.D.z false false 0
abbrev i := L.D.z false false 1
abbrev k := L.D.z false false 2
abbrev n := L.D.z false false 3
abbrev ρ := L.D.z false true 0
abbrev π := L.D.z false true 1
abbrev γ := L.D.z false true 2
abbrev δ := L.D.z false true 3
abbrev η := L.D.z true false 0
abbrev B := L.D.z true false 1
abbrev N := L.D.z true false 2
abbrev o := L.D.z true false 3

abbrev ξ := L.D.z true true 0
abbrev A := L.D.z true true 1
abbrev N₁ := L.D.z true true 2
abbrev o₁ := L.D.z true true 3

abbrev S := L.D.Q false false
abbrev Q := L.D.Q false true
abbrev H := L.D.A true false
abbrev H₁ := L.D.A true true
abbrev E := L.D.W false
abbrev W := L.D.W true

abbrev K := L.D.Q true true
end Frame

end
end SPR.N9.Minor

