import SPR.N9.Pencil.Price

/-!
# The inverse maximum is an actual physical reading
-/

namespace SPR.N9.Pencil

noncomputable section

open Split Bands Polynomial
variable {ptn : Pattern} [Trail ptn]
variable {M : Limit.Model ptn}

namespace Middle
variable (M : Limit.Model ptn) {t : ℝ}

def quot (N : Node M) :=
  (N.B (w M 1) * N.B (w M 3) * N.B (w M 5) * N.B (E M).ρ * N.B (E M).π) /
    (N.B (w M 2) * N.B (w M 4) * N.B (H M).α * N.B (H M).i)

set_option maxHeartbeats 550000 in
-- Clear the denominators from all four simultaneous physical products.
theorem normalize (N : Node M) :
    N.Q * po M / (pe M * base M * (E M).μ) = quot M N := by
  have hp : pe M ≠ 0 := (M.lead false).ne'
  have ho : po M ≠ 0 := (M.lead true).ne'
  have hk : k M ≠ 0 := (H M).kp.ne'
  have h₇ : w M 7 ≠ 0 := (M.wp 7 (by decide) (by decide)).ne'
  have h₆ : w M 6 ≠ 0 := (M.wp 6 (by decide) (by decide)).ne'
  have h₈ : w M 8 ≠ 0 := (M.wp 8 (by decide) (by decide)).ne'
  have he : N.pe = pe M / (k M / w M 7) *
      (N.B (w M 1) * N.B (w M 3) * N.B (w M 5)) := rfl
  have hh : N.po = po M / (k M / w M 8 * (k M / w M 6)) *
      (N.B (w M 2) * N.B (w M 4)) := rfl
  have h₁ := N.Bw 2 (by decide) (by decide)
  have h₂ := N.Bw 4 (by decide) (by decide)
  have h₃ := N.Bpos N.hi
  have h₄ := N.Bpos ((H M).ar.trans ((H M).rs.trans ((H M).si.trans N.hi)))
  rw [Node.Q,he,hh,Node.he,Node.ho,base,quot]
  field_simp [(E M).μp.ne',(E M).dp.ne',(H M).np.ne']

theorem attain :
    ∃ i : Fin 10, ∃ hi : 6 ≤ i, inverseMax M = quot M (row M i hi) ∧
      ∀ j : Fin 10, ∀ hj : 6 ≤ j, inverseMax M ≤ quot M (row M j hj) := by
  have h : ∃ i : Fin 10, ∃ hi : 6 ≤ i, price M = (row M i hi).Q := by
    unfold price
    rcases min_choice (min (row M 9 (by decide)).Q (row M 8 (by decide)).Q)
        (min (row M 7 (by decide)).Q (row M 6 (by decide)).Q) with h|h <;> rw [h]
    · rcases min_choice (row M 9 (by decide)).Q (row M 8 (by decide)).Q with h|h
      · exact ⟨9,by decide,h⟩
      exact ⟨8,by decide,h⟩
    rcases min_choice (row M 7 (by decide)).Q (row M 6 (by decide)).Q with h|h
    · exact ⟨7,by decide,h⟩
    exact ⟨6,by decide,h⟩
  obtain ⟨i,hi,h⟩ := h
  refine ⟨i,hi,?_,?_⟩
  · rw [inverseMax,h,normalize]
  intro j hj
  rw [← normalize,inverseMax]
  apply div_le_div_of_nonneg_right _ (mul_pos (mul_pos (M.lead false) (bp M)) (E M).μp).le
  apply mul_le_mul_of_nonneg_right _ (M.lead true).le
  unfold price
  have hj' : j = 9 ∨ j = 8 ∨ j = 7 ∨ j = 6 := by omega
  rcases hj' with rfl|rfl|rfl|rfl
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  exact (min_le_right _ _).trans (min_le_right _ _)

end Middle
end
end SPR.N9.Pencil

