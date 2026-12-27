import SPR.General.Loss.Subbox

/-!
# Two strict physical corners suffice

Every failure support has a positive contact outside any given two
corner labels. Consequently at least three of the four labels are used.
This general argument has no need for a list of admissible words.
-/

namespace SPR.General.Loss

open Polynomial Set

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

/-- A label is strict only on the positive imaginary semiaxis. The weak
solution may vanish at zero or have degree strictly less than `n`. -/
def StrictCorner (K : Box n) (b : ℝ[X]) (z : Bool × Bool) : Prop :=
  ∀ w : ℝ, 0 < w → 0 < Segment.pairing (corner K z.1 z.2) b w

private theorem remaining_pair {u v : Bool × Bool} (hne : u ≠ v) :
    ∃ x y : Bool × Bool, ∀ z : Bool × Bool, z = x ∨ z = y ∨ z = u ∨ z = v := by
  let s := (Finset.univ : Finset (Bool × Bool)) \ {u,v}
  have hc : s.card = 2 := by
    unfold s
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hne]
  obtain ⟨x,y,_,he⟩ := Finset.card_eq_two.mp hc
  refine ⟨x,y,fun z ↦ ?_⟩
  by_cases h : z ∈ ({u,v} : Finset (Bool × Bool))
  · exact Or.inr (Or.inr (by simpa using h))
  · have hh : z ∈ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩
    rw [he,Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.imp_right Or.inl

/-- Only the two given corners need to be strict, and only at positive
frequencies. The conclusion holds on the entire original box. -/
theorem hasSPR_of_two_strict_corners (hn : 3 ≤ n) (hs : K.Stable)
    (hb : b ≠ 0) (hd : b.natDegree ≤ n)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w)
    {u v : Bool × Bool} (hne : u ≠ v)
    (hu : StrictCorner K b u) (hv : StrictCorner K b v) : K.HasSPR := by
  by_contra hf
  obtain ⟨h,⟨A⟩⟩ := (failure_iff_given_weak hn hs hb hd hw).mp hf
  obtain ⟨x,y,hm⟩ := remaining_pair hne
  obtain ⟨i,hi,hx,hy⟩ := A.third_source h (corner_mem K x.1 x.2) (corner_mem K y.1 y.2)
  obtain ⟨w,hp,_,hz,he,ho⟩ := (A.row i).physical h hi
  have hh := (h.vertex (A.row i).mem hp.ne' hz).trans (contact_corner K b hp he ho)
  obtain ⟨z,hz'⟩ : ∃ z : Bool × Bool, (A.row i).den = corner K z.1 z.2 :=
    ⟨(_,_),hh⟩
  rcases hm z with rfl | rfl | rfl | rfl
  · exact hx hz'
  · exact hy hz'
  · rw [hz'] at hz
    exact (hu w hp).ne' hz
  · rw [hz'] at hz
    exact (hv w hp).ne' hz

end SPR.General.Loss

