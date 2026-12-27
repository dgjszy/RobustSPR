import SPR.N9.StaticEnd.Regular
import SPR.N9.StaticEnd.Insert
import SPR.N9.FourValues.Source

/-!
# Keep the physical box, the chart and the monic coefficient together

There is no independent choice of the terminal or the initial amplitude.
All marks used by the minor tests belong to the extracted chart.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Shift
open FinalFive FourValues

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

private theorem box_ext {J K : Box 9}
    (hl : J.lower = K.lower) (hu : J.upper = K.upper) : J = K := by
  cases J
  cases K
  simp only at hl hu
  congr

theorem same_box (h : Reference K b) : (fromBox h).box = K := by
  have he (u : Bool) : corner (fromBox h).box u u = corner K u u := by
    rw [← assemble_axes (corner (fromBox h).box u u), corner_even, corner_odd,
      Pack.physical, Pack.physical]
    exact assemble_axes (corner K u u)
  have eq (u : Bool) (j : Fin 9) :=
    congrArg (fun p : ℝ[X] => p.coeff j) (he u)
  apply box_ext
  · funext j
    simpa [corner_coeff] using eq (!(j.val / 2 % 2 == 0)) j
  funext j
  simpa [corner_coeff] using eq (j.val / 2 % 2 == 0) j

def linked (R : Realization K b d) (D : Data) (rev : Bool) : Prop :=
  if rev then D = invert R else ∃ f, D = origin R f

theorem linked.axes {R : Realization K b d} {D : Data} {rev : Bool}
    (h : linked R D rev) : (fromBox R.ref).axes rev = D.A := by
  cases rev
  · obtain ⟨f,rfl⟩ := (show ∃ f, D = origin R f from h)
    rfl
  · obtain rfl := (show D = invert R from h)
    rfl

theorem linked.monic {R : Realization K b d} {D : Data} {rev : Bool}
    (h : linked R D rev) (hw : ∀ i, K.lower i < K.upper i) :
    MonicChart D rev := by
  cases rev
  · obtain ⟨f,rfl⟩ := (show ∃ f, D = origin R f from h)
    exact FourValues.straight R hw f
  · obtain rfl := (show D = invert R from h)
    exact FourValues.reversed R hw

theorem ends (R : Realization K b d) (hw : ∀ i, K.lower i < K.upper i)
    (hd : atSingle d ∨ atFree d) :
    (∃ (M : Pole44.Chart) (rev : Bool) (hi : M.row = 6),
      linked R M.D rev ∧ Readings (M.minorRows hi) rev) ∨
    (∃ (M : FreePin.Layout) (rev : Bool),
      linked R M.D rev ∧ Readings M.minorRows rev) := by
  rcases hd with (h|h)|(h|h)
  · obtain ⟨M,hi,f,hf⟩ := Single.direct_source R h
    have he : linked R M.D false := ⟨f,hf⟩
    exact Or.inl ⟨M,false,hi,he,readings _ (he.monic hw)⟩
  · obtain ⟨M,hi,hf⟩ := Single.reciprocal_source R h
    have he : linked R M.D true := hf
    exact Or.inl ⟨M,true,hi,he,readings _ (he.monic hw)⟩
  · obtain ⟨M,f,hf⟩ := FreePin.direct_source R h
    have he : linked R M.D false := ⟨f,hf⟩
    exact Or.inr ⟨M,false,he,readings _ (he.monic hw)⟩
  · obtain ⟨M,hf⟩ := FreePin.reciprocal_source R h
    have he : linked R M.D true := hf
    exact Or.inr ⟨M,true,he,readings _ (he.monic hw)⟩

theorem ends_circuit (R : Realization K b d) (hw : ∀ i, K.lower i < K.upper i)
    (hd : atSingle d ∨ atFree d) :
    ∃ C : Circuit, C.M.box = K ∧ C.t 0 = 0 := by
  have key {D : Data} {rev : Bool} (h : D.Valid) (hn : Nine D) (hL : linked R D rev) :
      ∃ C : Circuit, C.M.box = K ∧ C.t 0 = 0 := by
    obtain ⟨C,he,_,ht,_⟩ := insert h hn _ hL.axes
    exact ⟨C, he ▸ same_box R.ref, ht⟩
  rcases ends R hw hd with ⟨M,_,hi,h,_⟩|⟨M,_,h,_⟩
  · exact key M.ok (single M hi) h
  exact key M.ok (free M) h

end
end SPR.N9.StaticEnd
