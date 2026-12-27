import SPR.N8.Recovery.Inner

/-!
# Structure of the limiting numerator

Use the inner box only for the general weak-numerator theorems. This
does not transfer the boundary contacts to an interior denominator.
Both the first and second ordinary coefficients are strictly positive,
including in the case of a lost constant coefficient.
-/

namespace SPR.N8.Shift.Run

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

variable {K : Box 8} (u : Run K)

theorem degree_lower : 0 < (numeratorPoly u.b).leadingCoeff ∧
    8 ≤ (numeratorPoly u.b).natDegree + 1 := by
  have ha := u.innerBox.contains_monicPoly u.innerBox.lower
    (fun j ↦ ⟨le_rfl,u.innerBox.ordered j⟩)
  exact weak_numerator_degree ha.1 ha.2.1 (u.inner_stable _ ha)
    (natDegree_numeratorPoly_le _) u.poly_ne (u.inner_weak _ ha)

theorem weak_core : ∃ e : ℕ, ∃ d : ℝ[X], e ≤ 1 ∧ numeratorPoly u.b = X^e * d ∧
    IsHurwitz d ∧ 0 < d.leadingCoeff ∧ 6 ≤ d.natDegree := by
  obtain ⟨e,d,he,hb,hd⟩ := weak_factor_hurwitz u.inner_stable u.poly_ne
    (natDegree_numeratorPoly_le _) u.inner_weak
    ⟨0,rfl,u.inner_active.1⟩ ⟨1,rfl,u.inner_active.2⟩
  have hn : d ≠ 0 := by intro hz; exact u.poly_ne (by simp [hb,hz])
  obtain ⟨hl,hg⟩ := u.degree_lower
  rw [hb,leadingCoeff_mul,leadingCoeff_X_pow,one_mul] at hl
  rw [hb,natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at hg
  exact ⟨e,d,he,hb,hd,hl,by omega⟩

theorem first_coeffs :
    0 < (numeratorPoly u.b).coeff 1 ∧ 0 < (numeratorPoly u.b).coeff 2 ∧
      0 < (numeratorPoly u.b).coeff 7 := by
  obtain ⟨e,d,he,hb,hd,hl,hg⟩ := u.weak_core
  have hp := Hurwitz.hurwitz_coeff_pos hd hl
  have h := u.degree_lower.2
  interval_cases e
  · rw [pow_zero,one_mul] at hb
    rw [hb] at h ⊢
    exact ⟨hp 1 (by omega),hp 2 (by omega),hp 7 (by omega)⟩
  · rw [pow_one] at hb
    rw [hb,coeff_X_mul,coeff_X_mul,coeff_X_mul]
    exact ⟨hp 0 (by omega),hp 1 (by omega),hp 6 hg⟩

theorem Q_zero : 0 < u.Q.eval 0 := by
  rw [Q,← coeff_zero_eq_eval_zero,coeff_oddAxis]
  simpa using u.first_coeffs.1

theorem hurwitz_of_pos (hp : 0 < u.P.eval 0) : IsHurwitz (numeratorPoly u.b) := by
  obtain ⟨e,d,he,hb,hd,_,_⟩ := u.weak_core
  interval_cases e
  · rwa [hb,pow_zero,one_mul]
  · simp [P,hb,← coeff_zero_eq_eval_zero,coeff_evenAxis] at hp

/-- Positive weak roots are simple even if the constant is lost.
The argument on the two factors follows the axis proof in General.ContactAxes. -/
theorem simple {x : ℝ} (hx : 0 < x) :
    (u.P.eval x = 0 → u.P.derivative.eval x ≠ 0) ∧
    (u.Q.eval x = 0 → u.Q.derivative.eval x ≠ 0) := by
  obtain ⟨e,d,he,hb,hd,_,hn⟩ := u.weak_core
  have hdeg : 1 ≤ d.natDegree := by omega
  unfold P Q
  have heven (h : (evenAxis d).eval x = 0) : (evenAxis d).derivative.eval x ≠ 0 := by
    intro hh
    simpa [hh] using residue_odd_even_neg hd hdeg hx h
  have hodd (h : (oddAxis d).eval x = 0) : (oddAxis d).derivative.eval x ≠ 0 := by
    intro hh
    simpa [hh] using residue_even_odd_pos hd hdeg hx h
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · simpa [hb] using And.intro heven hodd
  · rw [hb, pow_one, evenAxis_X_mul, oddAxis_X_mul]
    refine ⟨?_, heven⟩
    intro hr
    have hzero : (oddAxis d).eval x = 0 := by
      simp only [eval_mul, eval_neg, eval_X] at hr
      exact (mul_eq_zero.mp hr).resolve_left (neg_ne_zero.mpr hx.ne')
    simp only [derivative_mul, derivative_neg, derivative_X, eval_add, eval_mul, eval_neg,
      eval_one, eval_X, hzero, mul_zero, zero_add]
    exact mul_ne_zero (neg_ne_zero.mpr hx.ne') (hodd hzero)

end
end SPR.N8.Shift.Run
