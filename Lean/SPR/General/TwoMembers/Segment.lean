import SPR.Segment.Synthesis
import SPR.General.WeakNumeratorDegree
import SPR.General.Projective

/-!
# A strict common numerator of relative degree one on a nonconstant segment

Keep the numerator obtained by shifting the weak synthesis back from a
common margin. Strict positivity and the weak degree theorem determine
its actual degree. The exact normalized image of a raw box is convex.
-/

namespace SPR.General.WideBoxes.RawBox

open Polynomial Set Segment

variable {n : ℕ} {K : RawBox n} {p q : ℝ[X]}

/-- Pairwise ratio inequalities are affine constraints on the monic slice. -/
theorem Projective.blend_mem (hp : K.Projective p) (hq : K.Projective q)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : K.Projective (blend p q t) := by
  obtain ⟨hm, hd⟩ := blend_monic_degree hp.1 hq.1 hp.2.1 hq.2.1 t
  refine ⟨hm, hd, ?_, ?_⟩
  · intro i
    simp only [blend, coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rcases lt_or_eq_of_le ht.1 with ht' | ht'
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (hp.2.2.1 i).le)
        (mul_pos ht' (hq.2.2.1 i))
    · simpa only [← ht', sub_zero, zero_mul, one_mul, add_zero] using hp.2.2.1 i
  · intro i j
    simp only [blend, coeff_add, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (hp.2.2.2 i j) (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left (hq.2.2.2 i j) ht.1]

/-- Strict positivity for the two normalized members at actual degree n-1. -/
theorem distinct_pair (hn : 1 ≤ n) (hs : K.Stable) (hp : K.Projective p)
    (hq : K.Projective q) (he : p ≠ q) :
    ∃ b : ℝ[X], b.natDegree + 1 = n ∧ FrequencySPR p b ∧ FrequencySPR q b := by
  have hseg : Segment.Stable p q :=
    fun _ ht ↦ K.stable_iff_projective.mp hs _ (hp.blend_mem hq ht)
  have hd := hp.2.1.trans hq.2.1.symm
  obtain ⟨η, hη, hm⟩ := uniform_hurwitz_margin hp.1 hq.1 hd hseg
  have hs' := stable_shift_of_margin hm
  have he' : shift p (-η) ≠ shift q (-η) := by
    intro hh
    apply he
    simpa only [shift_shift, neg_add_cancel, shift_zero] using
      congrArg (fun u ↦ shift u η) hh
  obtain ⟨c, hc, hcd, hw, hw'⟩ := weak_synthesis
    (shift_monic hp.1 (-η)) (shift_monic hq.1 (-η))
    (by simpa only [shift_natDegree] using hd)
    (by simpa only [shift_natDegree, hp.2.1] using hn) hs' he'
  have weak {a : ℝ[X]} (h : ∀ w, 0 ≤ pairing a c w) :
      ∀ w : ℝ, 0 ≤ (value c (Complex.I * (w : ℂ)) / value a (Complex.I * (w : ℂ))).re := by
    intro w
    rw [real_ratio]
    exact div_nonneg (h w) (Complex.normSq_nonneg _)
  rw [shift_natDegree] at hcd
  have hl := strict_from_shifted_weak hη hs'.left hc hcd (weak hw)
  have hr := strict_from_shifted_weak hη hs'.right hc (hd ▸ hcd) (weak hw')
  have hd' : (shift c η).natDegree < n := by
    simpa only [shift_natDegree, hp.2.1] using hcd
  have hz : shift c η ≠ 0 := by
    intro hz
    have h := hl 0
    simp [hz, value] at h
  have hlow := (weak_numerator_degree hp.1 hp.2.1 hseg.left hd'.le hz
    (fun w ↦ (hl w).le)).2
  exact ⟨_, le_antisymm hd' hlow, hl, hr⟩

end SPR.General.WideBoxes.RawBox
