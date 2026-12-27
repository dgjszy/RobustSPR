import SPR.N9.Bend.Exclude
import SPR.N9.Beam.Close
import SPR.N9.Ratio.Peel

/-!
# Selecting one actual direction for a regular negative word
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain

/-- The first seven physical contacts in the orientation with positive gain.
The optional eighth contact is the later mark in region five. -/
structure Fan where
  D : Data
  ok : D.Valid
  left : Pin D 1 false
  right : Pin D 1 true
  early : Pin D 2 false
  late : Pin D 3 true
  low : Pin D 4 false
  high : Pin D 4 true
  fifth : Pin D 5 false
  down : 0 < gain D low.t high.t

/-- This keeps the link to the original weak numerator, including after reversal. -/
def Linked (D : Data) (p : Bool) : Prop :=
  ∃ L : Fan, (L.D = D ∨ L.D = D.flip) ∧ (p → Nonempty (Pin L.D 5 true))

variable {D : Data}

theorem direct (h : D.Valid)
    (a : Pin D 1 false) (b : Pin D 1 true) (u : Pin D 2 false) (v : Pin D 3 true)
    (f : Pin D 4 false) (g : Pin D 4 true) (w : Pin D 5 false) (y : Pin D 5 true)
    (m : Nonempty (Pin D 6 false) ∨ Nonempty (Pin D 7 false)) (q : Pin D 7 true) :
    ∃ L : Fan, L.D = D ∧ Nonempty (Pin L.D 5 true) := by
  have hh : gain D.flip g.t⁻¹ f.t⁻¹ ≤ 0 := by
    rcases m with ⟨⟨m⟩⟩|⟨⟨m⟩⟩
    · exact Narrow.one_side h.flip
        (Pin.reverse h (by decide) (by decide) q)
        (Pin.reverse h (by decide) (by decide) m)
        (Pin.reverse h (by decide) (by decide) y)
        (Pin.reverse h (by decide) (by decide) w)
        (Pin.reverse h (by decide) (by decide) g)
        (Pin.reverse h (by decide) (by decide) f)
    exact one_side h.flip
      (Pin.reverse h (by decide) (by decide) q)
      (Pin.reverse h (by decide) (by decide) m)
      (Pin.reverse h (by decide) (by decide) y)
      (Pin.reverse h (by decide) (by decide) w)
      (Pin.reverse h (by decide) (by decide) g)
      (Pin.reverse h (by decide) (by decide) f)
      (Pin.reverse h (by decide) (by decide) b)
      (Pin.reverse h (by decide) (by decide) a)
  have hg : 0 < gain D f.t g.t := by linarith only [allocate h f g,hh]
  exact ⟨⟨D,h,a,b,u,v,f,g,w,hg⟩,rfl,⟨y⟩⟩

theorem reverse (h : D.Valid)
    (a : Pin D 1 false) (b : Nonempty (Pin D 1 true) ∨ Nonempty (Pin D 2 true))
    (u : Pin D 3 false) (v : Pin D 3 true) (f : Pin D 4 false) (g : Pin D 4 true)
    (w : Pin D 5 false) (y : Pin D 6 true) (m : Pin D 7 false) (q : Pin D 7 true) :
    ∃ L : Fan, L.D = D.flip ∧ Nonempty (Pin L.D 5 true) := by
  have hh : gain D f.t g.t ≤ 0 := by
    rcases b with ⟨⟨b⟩⟩|⟨⟨b⟩⟩
    · exact one_side h a b u v f g m q
    exact Narrow.one_side h a b u v f g
  have hg : 0 < gain D.flip g.t⁻¹ f.t⁻¹ := by linarith only [allocate h f g,hh]
  exact ⟨⟨D.flip,h.flip,
    (Pin.reverse h (by decide) (by decide) q),
    (Pin.reverse h (by decide) (by decide) m),
    (Pin.reverse h (by decide) (by decide) y),
    (Pin.reverse h (by decide) (by decide) w),
    (Pin.reverse h (by decide) (by decide) g),
    (Pin.reverse h (by decide) (by decide) f),
    (Pin.reverse h (by decide) (by decide) v),
    hg⟩,rfl,⟨Pin.reverse h (by decide) (by decide) u⟩⟩

theorem self (h : D.Valid)
    (a : Pin D 1 false) (b : Pin D 1 true) (u : Pin D 2 false) (v : Pin D 3 true)
    (f : Pin D 4 false) (g : Pin D 4 true) (w : Pin D 5 false) (y : Pin D 6 true)
    (m : Pin D 7 false) (q : Pin D 7 true) : Linked D false := by
  by_cases hg : 0 < gain D f.t g.t
  · exact ⟨⟨D,h,a,b,u,v,f,g,w,hg⟩,.inl rfl,by simp⟩
  have hr : 0 < gain D.flip g.t⁻¹ f.t⁻¹ := by linarith only [allocate h f g,hg]
  exact ⟨⟨D.flip,h.flip,
    (Pin.reverse h (by decide) (by decide) q),
    (Pin.reverse h (by decide) (by decide) m),
    (Pin.reverse h (by decide) (by decide) y),
    (Pin.reverse h (by decide) (by decide) w),
    (Pin.reverse h (by decide) (by decide) g),
    (Pin.reverse h (by decide) (by decide) f),
    (Pin.reverse h (by decide) (by decide) v),
    hr⟩,.inr rfl,by simp⟩

end
end SPR.N9.Bend

