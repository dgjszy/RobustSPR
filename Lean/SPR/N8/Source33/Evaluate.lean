import SPR.N8.Source33.Extract

/-!
# One uniform change of scale for the four limiting spectra
-/

namespace SPR.N8.Source33

noncomputable section

open Polynomial General General.RadiusBound Five

open Data33 Grid33

variable {K : Box 8} {u : Shift.Run K} (T : Roots u) (g : u.Grid)


private theorem gain {a : ℝ} (ha : 0 < a) (b e h x y z : ℝ) :
    a*x*e + z*(b*y)*h = a * (x*e + z*y*(b/a*h)) := by
  field_simp

theorem weak (t : ℝ) : u.P.eval t = u.top * (frame T g).X t ∧
    u.Q.eval t = -u.Q.coeff 3 * (frame T g).C t :=
  ⟨T.even t,T.odd.2 t⟩

theorem divided (t : ℝ) :
    (Shift.quotient u.base.stable).eval t = -(frame T g).L t := by
  rw [T.atDivided,neg_mul,neg_mul]
  rfl

theorem readS (hc : pair u.cuts) (t : ℝ) :
    (u.lowerSpectrum false).eval t = u.top * (frame T g).S t := by
  rw [Shift.Run.lowerSpectrum,eval_add,eval_mul,eval_mul,
    (weak T g t).1,(weak T g t).2,divided T g,Frame.S,minus]
  simpa only [one_mul] using! gain (ends hc).2 (-u.Q.coeff 3) (-(frame T g).L t)
    ((u.H false).eval t) ((frame T g).X t) ((frame T g).C t) 1

theorem readQ (hc : pair u.cuts) (t : ℝ) :
    (u.lowerSpectrum true).eval t = u.top * (frame T g).Q t := by
  rw [Shift.Run.lowerSpectrum,eval_add,eval_mul,eval_mul,
    (weak T g t).1,(weak T g t).2,divided T g,Frame.Q,plus]
  simpa only [one_mul] using! gain (ends hc).2 (-u.Q.coeff 3) (-(frame T g).L t)
    ((u.H true).eval t) ((frame T g).X t) ((frame T g).C t) 1

theorem readP (hc : pair u.cuts) (t : ℝ) :
    (u.upperSpectrum false).eval t = u.top * (frame T g).P t := by
  rw [Shift.Run.upperSpectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,
    (weak T g t).1,(weak T g t).2,T.atUpper,Frame.P,minus]
  exact gain (ends hc).2 _ _ _ _ _ _

theorem readK (hc : pair u.cuts) (t : ℝ) :
    (u.upperSpectrum true).eval t = u.top * (frame T g).K t := by
  rw [Shift.Run.upperSpectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X,
    (weak T g t).1,(weak T g t).2,T.atUpper,Frame.K,plus]
  exact gain (ends hc).2 _ _ _ _ _ _

theorem spectra (hc : pair u.cuts) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ (frame T g).S t ∧ 0 ≤ (frame T g).P t ∧
    0 ≤ (frame T g).Q t ∧ 0 ≤ (frame T g).K t := by
  have h₁ := u.lower_nonneg false ht
  have h₂ := (u.corner_nonneg false ht).2
  have h₃ := u.lower_nonneg true ht
  have h₄ := (u.corner_nonneg true ht).2
  rw [readS T g hc] at h₁
  rw [readP T g hc] at h₂
  rw [readQ T g hc] at h₃
  rw [readK T g hc] at h₄
  exact ⟨nonneg_of_mul_nonneg_right h₁ (ends hc).2,nonneg_of_mul_nonneg_right h₂ (ends hc).2,
    nonneg_of_mul_nonneg_right h₃ (ends hc).2,nonneg_of_mul_nonneg_right h₄ (ends hc).2⟩

theorem zeroS (hc : pair u.cuts) {t : ℝ} {o : Bool} (h : Row u false false o t) :
    (frame T g).S t = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left (ends hc).2.ne'
  rw [← readS T g hc,Shift.Run.lowerSpectrum,eval_add,eval_mul,eval_mul]
  simpa only [ev,Bool.false_eq_true,↓reduceIte,one_mul] using h.read

theorem zeroQ (hc : pair u.cuts) {t : ℝ} {o : Bool} (h : Row u false true o t) :
    (frame T g).Q t = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left (ends hc).2.ne'
  rw [← readQ T g hc,Shift.Run.lowerSpectrum,eval_add,eval_mul,eval_mul]
  simpa only [ev,Bool.false_eq_true,↓reduceIte,one_mul] using h.read

theorem zeroP (hc : pair u.cuts) {t : ℝ} {o : Bool} (h : Row u true false o t) :
    (frame T g).P t = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left (ends hc).2.ne'
  rw [← readP T g hc,Shift.Run.upperSpectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X]
  exact h.read

theorem zeroK (hc : pair u.cuts) {t : ℝ} {o : Bool} (h : Row u true true o t) :
    (frame T g).K t = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left (ends hc).2.ne'
  rw [← readK T g hc,Shift.Run.upperSpectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X]
  exact h.read

end
end SPR.N8.Source33
