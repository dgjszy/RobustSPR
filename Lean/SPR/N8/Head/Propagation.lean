import SPR.N8.Head.Convex

/-!
# A direct upper bound on the fourth-degree residual

Subtract an affine multiple of the three comparison factors to remove
the leading coefficient of the residual. Earlier secants of the quotient
are then bounded by that same coefficient. The proof uses neither
a root decomposition of the quartic nor strict separation of g and j.
-/

namespace SPR.N8.Head

open Polynomial

noncomputable section

/-- Quartic quotient used on both chords. -/
def value (J : ℝ[X]) (r g j t : ℝ) := J.eval t / ((t-r)*(g-t)*(j-t))

variable {J : ℝ[X]} {r a b c x y g j : ℝ}

/-- Remove the leading term by an affine multiple of three prescribed factors. -/
theorem cubic (hd : J.natDegree ≤ 4) (r g j m : ℝ) :
    ∃ N : ℝ[X], N.natDegree ≤ 3 ∧
      ∀ t, N.eval t = J.eval t - (J.coeff 4*t+m)*((t-r)*(g-t)*(j-t)) := by
  let T := (X - C r)*(X - C g)*(X - C j)
  let P := C (J.coeff 4)*X+C m
  have ht : T.Monic := ((monic_X_sub_C r).mul (monic_X_sub_C g)).mul (monic_X_sub_C j)
  have hd' : T.natDegree = 3 := by
    simp only [T,natDegree_mul ((monic_X_sub_C r).mul (monic_X_sub_C g)).ne_zero
      (monic_X_sub_C j).ne_zero,natDegree_mul (monic_X_sub_C r).ne_zero (monic_X_sub_C g).ne_zero,
      natDegree_X_sub_C]
  have hp : P.natDegree ≤ 1 := by
    unfold P
    compute_degree
  have hc : (J-P*T).coeff 4 = 0 := by
    have hh : T.coeff 3 = 1 := hd' ▸ ht.coeff_natDegree
    rw [coeff_sub,show 4 = 1+3 by rfl,coeff_mul_add_eq_of_natDegree_le hp hd'.le,hh]
    simp [P]
  refine ⟨J-P*T,?_,fun t ↦ ?_⟩
  · have h₁ := natDegree_mul_le.trans (Nat.add_le_add hp hd'.le)
    have h₂ := (natDegree_sub_le J (P*T)).trans (max_le hd h₁)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rcases (show i = 4 ∨ 4 < i by omega) with rfl | h
    · exact hc
    · exact coeff_eq_zero_of_natDegree_lt (h₂.trans_lt h)
  · simp only [P,T,eval_sub,eval_mul,eval_add,eval_C,eval_X]
    ring

/-- A descending late chord forces both preceding chord slopes below
the leading coefficient, even when the right poles coincide. -/
theorem propagate (hd : J.natDegree ≤ 4) (ht : 0 ≤ J.coeff 4)
    (hr : 0 ≤ J.eval r) (hg : 0 ≤ J.eval g)
    (ha : r < a) (hab : a < b) (hbx : b ≤ x) (hxy : x < y) (hy : y < g) (hj : g ≤ j)
    (hl : value J r g j y < value J r g j x) :
    value J r g j b - value J r g j a < J.coeff 4 * (b-a) := by
  let m := value J r g j b - J.coeff 4 * b
  obtain ⟨N,hN,he⟩ := cubic hd r g j m
  have hr' : 0 ≤ N.eval r := by rw [he]; simpa using hr
  have hg' : 0 ≤ N.eval g := by rw [he]; simpa using hg
  have h (t : ℝ) (hrt : r < t) (htg : t < g) :
      inner N r g t = (value J r g j t - J.coeff 4 * t - m) * (j-t) := by
    have h₁ := sub_pos.mpr hrt
    have h₂ := sub_pos.mpr htg
    have h₃ := sub_pos.mpr (htg.trans_le hj)
    rw [inner,he,value]
    field_simp
    ring
  have hbg := hbx.trans_lt (hxy.trans hy)
  have hax := hab.trans_le hbx
  have hrx := ha.trans hax
  have hnb : inner N r g b = 0 := by rw [h b (ha.trans hab) hbg]; simp [m]
  by_contra! hn
  have hna : inner N r g a ≤ 0 := by
    rw [h a ha (hab.trans hbg)]
    apply mul_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr ((hab.trans hbg).trans_le hj).le)
    dsimp only [m]
    linarith only [hn]
  obtain ⟨hx,hxy'⟩ := rising hN hr' hg' ha hab hbx hxy hy hna hnb
  rw [h x hrx (hxy.trans hy)] at hx hxy'
  rw [h y (hrx.trans hxy) hy] at hxy'
  have hyj := sub_pos.mpr (hy.trans_le hj)
  have hxj := sub_pos.mpr ((hxy.trans hy).trans_le hj)
  have h₁ := nonneg_of_mul_nonneg_left hx hxj
  have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_left hxy.le j) h₁
  have h₃ := le_of_mul_le_mul_right (h₂.trans hxy') hyj
  linarith only [hl,h₃,mul_le_mul_of_nonneg_left hxy.le ht]

/-- The upper bound at the first weak odd root follows just from the
two chord comparisons. No normalization by a length unit is necessary. -/
theorem cap (hd : J.natDegree ≤ 4) (ht : 0 ≤ J.coeff 4)
    (hr : 0 ≤ J.eval r) (hg : 0 ≤ J.eval g) (ha : r < a) (hab : a < b)
    (hbc : b < c) (hcx : c < x) (hxy : x < y) (hy : y < g) (hj : g ≤ j)
    (he : value J r g j a * (c - a) < value J r g j b * (c - b))
    (hl : value J r g j y < value J r g j x) :
    value J r g j c < J.coeff 4 * ((c-a) + (c-b)) := by
  have h₁ := propagate hd ht hr hg ha hab (hbc.trans hcx).le hxy hy hj hl
  have h₂ := propagate hd ht hr hg (ha.trans hab) hbc hcx.le hxy hy hj hl
  have h₃ : value J r g j b < J.coeff 4 * (c-a) := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hab).le
    linarith only [he,mul_lt_mul_of_pos_right h₁ (sub_pos.mpr (hab.trans hbc))]
  linarith only [h₂,h₃]

end
end SPR.N8.Head
