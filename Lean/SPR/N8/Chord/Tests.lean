import SPR.N8.Chord.Purchase

/-!
# Two tests of the residual quartic

By taking a difference at e and Y we remove the middle coefficient.
The second difference uses 1 and Y. Both are compared with the same
strict upper price. The value at 1 is only required to be nonnegative.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

/-- First normalized difference. -/
def core := (P.ratio-1)*P.total+P.massRoot*P.lastSlope-P.firstSlope

/-- Sum-independent part of the second difference. -/
def mid := P.Y+2*P.ell-P.prod/P.Y-P.firstSlope

theorem core_eq (F : P.Sheets) :
    P.core = P.massRoot * (F.Q.d / F.Q.e) - F.Q.b := by
  rw [F.front,F.last,core,ratio]
  ring

theorem mid_eq (F : P.Sheets) :
    P.mid - P.M = 2 * (P.Y + P.ell) - F.Q.b := by
  rw [F.front,mid,M]
  ring

theorem core_mass (F : P.Sheets) : P.massRoot * (P.core + F.Q.b) = F.Q.d := by
  rw [P.core_eq F,sub_add_cancel,← mul_assoc,← sq,massRoot,mul_pow,
    ← P.ell_mass F,mul_div_cancel₀ _ F.ep.ne']

theorem diff_e (F : P.Sheets) :
    F.poly P.Y * P.ell ^ 2 - F.poly P.ell * P.Y ^ 2 =
      (P.Y - P.ell) * P.Y ^ 2 * P.ell ^ 2 * P.core := by
  rw [F.poly_eq,F.poly_eq,P.ell_mass F,← P.core_mass F,massRoot]
  ring

theorem diff_one (F : P.Sheets) :
    F.poly 1 * P.Y ^ 2 - F.poly P.Y = (1 - P.Y) * P.Y ^ 2*
      (P.ell * P.core + (1 - P.ell) * (P.mid - P.M) + (1 - P.Y) * (1 - P.ell) ^ 2) := by
  rw [F.poly_eq,F.poly_eq,P.ell_mass F,← P.core_mass F,massRoot,P.mid_eq F]
  ring

theorem core_lt (F : P.Sheets) (hs : P.switched = true) : P.core < P.delta * P.M := by
  have h := mul_lt_mul_of_pos_right (P.purchase F hs) (sq_pos_of_pos P.ell_pos)
  have hx := mul_nonneg (F.pos P.ell₁.le) (sq_nonneg P.Y)
  apply lt_of_mul_lt_mul_left _
    (mul_pos (mul_pos (sub_pos.mpr (P.ellY hs)) (sq_pos_of_pos P.Yp))
      (sq_pos_of_pos P.ell_pos)).le
  rw [← P.diff_e F,delta]
  rw [V] at h
  linarith only [h,hx]

theorem other_pos (F : P.Sheets) (hs : P.switched = true) :
    0 < P.ell * P.core + (1 - P.ell) * (P.mid - P.M) + (1 - P.Y) * (1 - P.ell) ^ 2 + P.V * P.M := by
  have ht := mul_nonneg (F.pos (le_refl 1)) (sq_nonneg P.Y)
  apply pos_of_mul_pos_right _ (mul_pos (sub_pos.mpr P.Y1) (sq_pos_of_pos P.Yp)).le
  rw [mul_add,← P.diff_one F]
  linarith only [ht,P.purchase F hs]

/-- Remove the first difference, leaving an upper bound for M. -/
theorem M_upper (F : P.Sheets) (hs : P.switched = true) :
    (1 - P.Y * P.factor) * P.M < P.mid + (1 - P.Y) * (1 - P.ell) := by
  have h := mul_lt_mul_of_pos_left (P.core_lt F hs) P.ell_pos
  have hh := P.other_pos F hs
  rw [V] at hh
  rw [delta] at h
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr P.ell₁.le)
  linarith only [h,hh]

end
end SPR.N8.Back.Expanded
