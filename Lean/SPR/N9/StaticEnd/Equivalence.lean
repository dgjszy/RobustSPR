import SPR.N9.StaticEnd.Source
import SPR.N9.StaticEnd.Failure

/-!
# A finite algebraic alternative for the full ninth-degree problem

The forward direction uses the five surviving witnesses. The reverse
direction works with arbitrary corner labels and requires no first-loss
hypothesis, no conditions away from the ten nodes and no limiting data.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound
open FinalFive Shift Bands

/-- Every selected witness gives a circuit on the same physical box.
The weak numerator may have a missing endpoint, hence the distinction
between a zero node and an all-positive list. -/
theorem from_failure (hf : ¬ SPR.General.P 9) : Nonempty Circuit := by
  rcases trichotomy.mp hf with h|⟨_,_,_,hw,hd,⟨R⟩⟩|⟨_,_,_,hw,hd,⟨R⟩⟩
  · obtain ⟨_,_,⟨R⟩⟩ := h.physical
    obtain ⟨C,_⟩ := ten R rfl
    exact ⟨C⟩
  · obtain ⟨C,_⟩ := ends_circuit R hw (Or.inl hd)
    exact ⟨C⟩
  obtain ⟨C,_⟩ := ends_circuit R hw (Or.inr hd)
  exact ⟨C⟩

theorem criterion : ¬ SPR.General.P 9 ↔ Nonempty Circuit :=
  ⟨from_failure, fun ⟨C⟩ => C.failure⟩

/-- Keeping just the selected static layouts is also exact. In these
two branches the absolute monic coefficient and all joint readings
are imposed on a single pair of physical and weak axes. -/
def oneEnd :=
  (∃ (M : Pole44.Chart) (rev : Bool) (hi : M.row = 6),
    unitTop M.D rev ∧ Readings (M.minorRows hi) rev) ∨
  (∃ (M : FreePin.Layout) (rev : Bool),
    unitTop M.D rev ∧ Readings M.minorRows rev)

theorem retained :
    ¬ SPR.General.P 9 ↔ Trim.Realized Limit.last ∨ oneEnd := by
  constructor
  · have key {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d)
        (hw : ∀ i, K.lower i < K.upper i) (hd : atSingle d ∨ atFree d) : oneEnd := by
      rcases ends R hw hd with ⟨M,r,hi,hl,he⟩|⟨M,r,hl,he⟩
      · exact Or.inl ⟨M,r,hi,located (K := K) (by
          cases r <;> exact hl.axes.symm),he⟩
      exact Or.inr ⟨M,r,located (K := K) (by cases r <;> exact hl.axes.symm),he⟩
    intro hf
    rcases trichotomy.mp hf with h|⟨_,_,_,hw,hd,⟨R⟩⟩|⟨_,_,_,hw,hd,⟨R⟩⟩
    · exact Or.inl h
    · exact Or.inr (key R hw (Or.inl hd))
    exact Or.inr (key R hw (Or.inr hd))
  rintro (h|⟨M,_,hi,hu,_⟩|⟨M,_,hu,_⟩)
  · exact trichotomy.mpr (Or.inl h)
  · exact failure M.ok (single M hi) hu
  exact failure M.ok (free M) hu

end
end SPR.N9.StaticEnd
