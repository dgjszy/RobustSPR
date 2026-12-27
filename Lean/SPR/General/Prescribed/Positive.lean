import SPR.General.Prescribed.Degree

/-!
# Exact strict synthesis supplies a closed half-plane test

The physical denominator need not be monic. A positive leading
coefficient is used only to choose the sign of the numerator vector.
-/

namespace SPR.General.Prescribed

open Polynomial WideBoxes

noncomputable section

variable {n : ℕ} {K : RawBox n} {a f g : ℝ[X]}

theorem lead (ha : K.Contains a) : 0 < a.leadingCoeff := by
  rw [leadingCoeff, ha.1]
  exact K.coeff_pos ha (Fin.last n)

theorem proper (ha : 0 < a.leadingCoeff) (hs : IsHurwitz a)
    (hd : f.natDegree = a.natDegree) (hp : ∀ w, 0 < ratioRe a f w) :
    f ≠ 0 ∧ (∀ j, 0 ≤ f.coeff j) ∧ Pass a f := by
  let r := a.leadingCoeff⁻¹
  let p := C r * a
  have hr : 0 < r := inv_pos.mpr ha
  have hm : p.Monic := by
    rw [Monic, show p = C r * a from rfl, leadingCoeff_mul, leadingCoeff_C]
    exact inv_mul_cancel₀ ha.ne'
  have hdeg : p.natDegree = a.natDegree := natDegree_C_mul hr.ne'
  have hsr : IsHurwitz p := by
    have hz : (algebraMap ℝ ℂ) r ≠ 0 := by
      rw [Complex.coe_algebraMap]
      exact_mod_cast hr.ne'
    simpa only [p, IsHurwitz, IsRoot, Polynomial.map_mul, map_C, eval_mul, eval_C,
      mul_eq_zero, hz, false_or] using hs
  have hn : f ≠ 0 := by intro h; simpa [ratioRe, h] using hp 0
  have ht (w) : 0 < ratioRe p f w := by
    simp only [p, ratioRe, eval₂_mul, eval₂_C, Complex.coe_algebraMap, mul_comm (r : ℂ),
      div_mul_eq_div_div, Complex.div_ofReal_re]
    exact div_pos (hp w) hr
  refine ⟨hn, Pole.coeff_nonneg hm hdeg hsr hd hn ht, fun z hz ↦ ?_⟩
  have hu : 0 < (Segment.value f z / Segment.value p z).re := by
    rcases hz.eq_or_lt with h | h
    · have he : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [← h]
      rw [he]
      exact ht z.im
    · exact weak_ratio_interior hm hdeg hsr hd.le hn (fun w ↦ (ht w).le) h
  have hpos := dot_sign hu
  have he : Segment.value p z = (r : ℂ) * Segment.value a z := by
    simp only [p, Segment.value, eval₂_mul, eval₂_C, Complex.coe_algebraMap]
  rw [he, dot_scale] at hpos
  exact (pos_of_mul_pos_right hpos hr.le).le

theorem on_box (hs : K.Stable) (hg : IsHurwitz g) (hl : 0 < g.leadingCoeff)
    (H : FixedFactor.Solved K g) :
    ∃ f : ℝ[X], f ≠ 0 ∧ f.natDegree = n + g.natDegree ∧ (∀ j, 0 ≤ f.coeff j) ∧
      ∀ a, K.Contains a → Pass (g * a) f := by
  obtain ⟨f, hd, hp⟩ := H
  have hh (a) (ha : K.Contains a) := proper (a := g * a)
    (by rw [leadingCoeff_mul]; exact mul_pos hl (lead ha))
    (Polytope.hurwitz_mul (hs _ ha) hg) (hd.trans (FixedFactor.degree ha hg).symm)
    (hp _ ha)
  obtain ⟨hne, hnn, _⟩ := hh _ (K.corner_contains 0)
  exact ⟨f, hne, hd, hnn, fun a ha ↦ (hh a ha).2.2⟩

theorem Pass.boundary {a f : ℝ[X]} (h : Pass a f) (w : ℝ) :
    0 ≤ Segment.pairing a f w := h _ (show 0 ≤ (axis w).re by simp [axis])

end

end SPR.General.Prescribed
