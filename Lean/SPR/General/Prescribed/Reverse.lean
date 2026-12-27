import SPR.General.Prescribed.Escape

/-!
# Reverse the factors when the upper obstruction is on the reversed support

Flip both the fixed factor and the variable source, including their
actual leading coefficients. At zero use the signs of the top coefficients
instead of the formula for a nonzero imaginary frequency.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes Set

noncomputable section

variable {n q : ℕ} {K : RawBox n} {D : Set (RowSpace q)} {g : ℝ[X]}

theorem reversed_valid (hd : g.natDegree = q) (hg : IsHurwitz g) (hl : 0 < g.leadingCoeff) :
    (reflect q g).natDegree = q ∧ IsHurwitz (reflect q g) ∧
      0 < (reflect q g).leadingCoeff := by
  have h0 := Hurwitz.hurwitz_coeff_pos hg hl 0 (Nat.zero_le _)
  have ht := RawBox.reflected_degree hd.le h0.ne'
  refine ⟨ht, ?_, ?_⟩
  · intro z hz
    have hv : Segment.value (reflect q g) z = 0 := by
      simpa [IsRoot, eval_map, Segment.value] using hz
    have hn : z ≠ 0 := by
      intro h
      have he : (reflect q g).coeff 0 = 0 := by simpa [h, Segment.value] using hv
      rw [coeff_reflect, revAt_zero, ← hd, coeff_natDegree] at he
      exact hl.ne' he
    have hval : Segment.value g z⁻¹ = 0 := by
      rw [← RawBox.value_flip hd.le (inv_ne_zero hn), inv_inv, hv, zero_mul]
    have hi := hg z⁻¹ (by simpa [IsRoot, Segment.value, eval_map] using hval)
    rw [Complex.inv_re] at hi
    exact neg_of_div_neg_left hi (Complex.normSq_nonneg _)
  · rw [leadingCoeff, ht, coeff_reflect, revAt_le le_rfl, Nat.sub_self]
    exact h0

theorem reverse (hs : K.Stable) (hd : g.natDegree = q) (hg : IsHurwitz g)
    (hl : 0 < g.leadingCoeff) (h : FixedFactor.Solved K.flip g) :
    FixedFactor.Solved K (reflect q g) := by
  obtain ⟨he, _, _⟩ := reversed_valid hd hg hl
  obtain ⟨f, hf, hw⟩ := h
  rw [hd, Nat.add_comm] at hf
  have ha := K.flip.corner_contains 0
  have hlead : 0 < (g * K.flip.corner 0).leadingCoeff := by
    rw [leadingCoeff_mul]
    exact mul_pos hl (lead ha)
  have hdeg := FixedFactor.degree ha hg
  rw [hd, Nat.add_comm] at hdeg
  obtain ⟨hn, hnn, _⟩ := proper hlead
    (Polytope.hurwitz_mul (RawBox.stable_flip hs _ ha) hg) (hf.trans hdeg.symm) (hw _ ha)
  have hf0 : f.coeff 0 ≠ 0 := by
    intro hc
    have HH := hw _ ha 0
    simp [ratioRe, hc] at HH
  have htop : 0 < f.coeff (q + n) :=
    (hnn _).lt_of_ne (by rw [← hf, coeff_natDegree]; exact (leadingCoeff_ne_zero.mpr hn).symm)
  have hr := RawBox.reflected_degree hf.le hf0
  refine ⟨reflect (q + n) f, by rw [hr, he, Nat.add_comm], fun a hmem w ↦ ?_⟩
  by_cases hzero : w = 0
  · subst w
    have hnum : 0 < (reflect (q + n) f).coeff 0 := by rw [coeff_reflect, revAt_zero]; exact htop
    have hden : 0 < (reflect q g * a).coeff 0 := by
      have hq : 0 < g.coeff q := by rw [← hd, coeff_natDegree]; exact hl
      simpa [coeff_reflect] using mul_pos hq (K.coeff_pos hmem 0)
    have hz (a b : ℝ[X]) (ha : 0 < a.coeff 0) (hb : 0 < b.coeff 0) :
        0 < ratioRe a b 0 := by
      simpa [ratioRe, Complex.div_ofReal_re] using div_pos hb ha
    exact hz _ _ hden hnum
  · have hh : (reflect q g * a).natDegree ≤ q + n :=
      natDegree_mul_le.trans (Nat.add_le_add he.le hmem.1.le)
    rw [RawBox.ratio_flip hh hr.le hzero, reflect_mul _ _ he.le hmem.1.le,
      reflect_reflect, reflect_reflect]
    exact hw _ (RawBox.mem_flip hmem) _

def rev (u : RowSpace q) : RowSpace q := fun i ↦ u i.rev

theorem rev_poly (u : RowSpace q) : numeratorPoly (rev u) = reflect q (numeratorPoly u) := by
  ext j
  by_cases hj : j ≤ q
  · let i : Fin (q + 1) := ⟨j, by omega⟩
    rw [coeff_reflect, revAt_le hj, ← show i.rev.val = q - j by
      rw [Fin.val_rev]; simp only [i]; omega]
    exact (coeff_numeratorPoly _ i).trans (coeff_numeratorPoly _ i.rev).symm
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_numeratorPoly_le _).trans_lt
      (lt_of_not_ge hj)), coeff_eq_zero_of_natDegree_lt
        ((natDegree_reflect_le.trans (max_le le_rfl (natDegree_numeratorPoly_le _))).trans_lt
          (lt_of_not_ge hj))]

theorem rev_compact (hc : IsCompact D) : IsCompact (rev '' D) := by
  apply hc.image
  apply continuous_pi
  intro i
  exact continuous_apply _

theorem rev_valid (hv : Valid D) (he : ∀ u ∈ D, (numeratorPoly u).natDegree = q) :
    Valid (rev '' D) := by
  rintro _ ⟨u, hu, rfl⟩
  rw [rev_poly]
  exact (reversed_valid (he u hu) (hv u hu).1 (hv u hu).2).2

end

end SPR.General.Prescribed
