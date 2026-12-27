import SPR.N9.SplitGain.Gain

/-!
# A normalized prefix on the side with strictly positive low gain
-/

namespace SPR.N9.SplitGain

noncomputable section

open Bands Ratio Normal

theorem rescale {x y a z : ℝ} (ha : 0 < a) (hx : z < x) (hy : z < y) :
    step (x / a) (y / a) (z / a) = step x y z := by
  rw [step,step,← sub_div,← sub_div,changeLog,changeLog,
    Real.log_div (sub_pos.mpr hy).ne' ha.ne',Real.log_div (sub_pos.mpr hx).ne' ha.ne']
  ring

theorem same (M : Units.Change) {D : Data} (x : Pin D 4 false) (y : Pin D 4 true) :
    gain (M.move D) (M.pin x).t (M.pin y).t = gain D x.t y.t := by
  have hw (k : ℕ) (hp : 1 ≤ k) (hk : k ≤ 4) :=
    rescale M.hp (x.left k hp hk) (y.left k hp hk)
  have hz (e : Bool) (k : Fin 4) (hk : level e k ≤ 3) :=
    rescale M.hp (x.after e false k (by cases e <;> decide) hk)
      (y.after e false k (by cases e <;> decide) (by change level e k ≤ 5; omega))
  have h₀ := rescale M.hp x.pos y.pos
  rw [zero_div] at h₀
  simp only [gain,Units.Change.move,Units.Change.pin]
  rw [hw 1 (by decide) (by decide),hw 2 (by decide) (by decide),hw 3 (by decide) (by decide),
    hw 4 (by decide) (by decide),h₀,hz false 0 (by decide),hz false 1 (by decide),
    hz true 0 (by decide)]

structure Frame where
  D : Data
  ok : D.Valid
  weak : ∀ e, (D.P e).coeff 4 = 1
  first : Pin D 1 false
  low : Pin D 3 false
  high : Pin D 3 true
  left : Pin D 4 false
  right : Pin D 4 true
  stepEq : low.t = first.t + 1
  down : 0 < gain D left.t right.t

theorem choose {D : Data} (h : D.Valid)
    (a : Pin D 1 false) (u : Pin D 3 false) (v : Pin D 3 true)
    (f : Pin D 4 false) (g : Pin D 4 true) (b : Pin D 2 true)
    (hg : 0 < gain D f.t g.t) :
    ∃ L : Frame, Nonempty (Pin L.D 2 true) := by
  have hu := (a.right 2 (by decide) (by decide)).trans (u.left 2 (by decide) (by decide))
  obtain ⟨M,he,hm,_⟩ := Units.Change.choose h (sub_pos.mpr hu)
  refine ⟨⟨M.move D,M.valid _ h,hm,M.pin a,M.pin u,M.pin v,M.pin f,M.pin g,?_,?_⟩,⟨M.pin b⟩⟩
  · change u.t / M.h = a.t / M.h + 1
    have hh := M.hp
    field_simp
    linarith only [he]
  · rwa [same]

namespace Frame

variable (L : Frame)

abbrev a := L.first.t
abbrev u := L.low.t
abbrev v := L.high.t
abbrev f := L.left.t
abbrev g := L.right.t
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
abbrev L₃ := L.D.z true false 2
abbrev o := L.D.z true false 3

abbrev ξ := L.D.z true true 0
abbrev A := L.D.z true true 1
abbrev N := L.D.z true true 2
abbrev W₄ := L.D.z true true 3

abbrev S := L.D.Q false false
abbrev Q := L.D.Q false true
abbrev H := L.D.A true false
abbrev H₁ := L.D.A true true
abbrev E := L.D.W false
abbrev W := L.D.W true

abbrev K := L.D.Q true true

abbrev P := L.D.Q true false
abbrev X := L.D.P false
abbrev C := L.D.P true
abbrev F := L.D.A false false
abbrev F₁ := L.D.A false true
abbrev κ := L.F.coeff 4
abbrev μ := L.F₁.coeff 4
abbrev θ := L.H₁.coeff 4

end Frame

end
end SPR.N9.SplitGain

