import SPR.N8.Translation.Interlacing

/-!
# Finite endpoint certificate for the stability of an octic box

Use both physical zeros in each of the seven bands. Only distinct bands
must be strictly separated. For every actual member the intermediate
value theorem recovers an interlacing pair of axes, including singleton bands.
-/

namespace SPR.N8

open Polynomial Set SPR.General SPR.General.RadiusBound

noncomputable section

/-- Four even and three odd endpoint root pairs, in increasing band order. -/
structure BandCertificate (K : Box 8) where
  root : Fin 7 → Bool → ℝ
  top : 0 < K.lower 7
  pos : ∀ j e, 0 < root j e
  zeros : ∀ j e, (bandEnd K j e).eval (root j e) = 0
  gaps : ∀ i j, i < j → ∀ e f, root i e < root j f

namespace BandCertificate

variable {K : Box 8} (B : BandCertificate K)

/-- The two endpoint roots bracket a true member root in either order. -/
theorem between {a : ℝ[X]} (ha : K.Contains a) (j : Fin 7) :
    ∃ x, x ∈ Set.uIcc (B.root j false) (B.root j true) ∧
      (bandAxis j a).eval x = 0 := by
  have hl : 0 ≤ (bandAxis j a).eval (B.root j false) := by
    have hv := parityEnd_bounds ha (B.pos j false).le
    rw [← B.zeros j false]
    unfold bandEnd bandAxis
    split
    · exact hv.1
    · exact hv.2.2.1
  have hu : (bandAxis j a).eval (B.root j true) ≤ 0 := by
    have hv := parityEnd_bounds ha (B.pos j true).le
    rw [← B.zeros j true]
    unfold bandEnd bandAxis
    split
    · exact hv.2.1
    · exact hv.2.2.2
  rcases le_total (B.root j false) (B.root j true) with h | h
  · rw [uIcc_of_le h]
    exact intermediate_value_Icc' h (bandAxis j a).continuous.continuousOn ⟨hu,hl⟩
  · rw [uIcc_of_ge h]
    exact intermediate_value_Icc h (bandAxis j a).continuous.continuousOn ⟨hu,hl⟩

include B in
/-- No universal stability premise is needed given the fourteen root readings. -/
theorem stable : K.Stable := by
  intro a ha
  choose x hx hz using fun j ↦ B.between ha j
  have hp (i : Fin 7) : 0 < x i :=
    (lt_min (B.pos i false) (B.pos i true)).trans_le (hx i).1
  have hm : StrictMono x := by
    intro i j hij
    refine (hx i).2.trans_lt (lt_of_lt_of_le ?_ (hx j).1)
    exact max_lt (lt_min (B.gaps i j hij _ _) (B.gaps i j hij _ _))
      (lt_min (B.gaps i j hij _ _) (B.gaps i j hij _ _))
  let e (i : Fin 4) := x ⟨2*i.val, by omega⟩
  let o (i : Fin 3) := x ⟨2*i.val+1, by omega⟩
  have ht := B.top.trans_le (ha.2.2 7).1
  apply hurwitz_of_octic_bands ha.1 ha.2.1 ht e o (fun _ ↦ hp _)
  · intro j
    exact ⟨hm (Fin.lt_def.mpr (by simp)),hm (Fin.lt_def.mpr (by simp; omega))⟩
  · intro i
    have he := hz ⟨2*i.val,by omega⟩
    simpa [bandAxis,e] using he
  · intro i
    have ho := hz ⟨2*i.val+1,by omega⟩
    simpa [bandAxis,o,show (2*i.val+1)%2 ≠ 0 by omega] using ho

/-- Every stable box supplies such a finite band witness. -/
def of_stable (hs : K.Stable) : BandCertificate K where
  root := bandPoint hs
  top := by
    have ha := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl,K.ordered j⟩)
    have ht := Hurwitz.hurwitz_coeff_pos (hs _ ha)
      (by rw [ha.1.leadingCoeff]; norm_num) (7 : Fin 8).val (by rw [ha.2.1]; decide)
    rwa [coeff_monicPoly] at ht
  pos := bandPoint_pos hs
  zeros := bandEnd_root hs
  gaps i j hij e f := by
    rw [← sourcePhaseBands_same,← sourcePhaseBands_same]
    exact sourcePhaseBands_lt hs _ _ hij

end BandCertificate
end
end SPR.N8
