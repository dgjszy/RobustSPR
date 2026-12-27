import SPR.N8.Chord44.Radicals

/-!
# Eliminating the sum of the two first roots

Multiply the reverse slope by BS. This also leaves an error with a
known sign because the square of the remaining scale is less than BS.
-/

namespace SPR.N8.Chord44.Expanded

noncomputable section

variable (P : Expanded)

/-- Difference of endpoint slopes after cancellation of B + S. -/
def defect :=
  2 * (P.p + P.invA * P.ell) * (1 - P.σ) - 1
    -P.invA * (P.H + P.L + 3 - 2 * P.X - 2 * P.Y + P.u - P.q)
    +P.q * (1 / P.H + 1 / P.L + 3 - 2 / P.X - 2 / P.Y - P.ν)

private theorem estimate (f : ℝ) (hf : f ≤ 2 * P.ell) :
    2 * (P.T + P.ell) * (1 - P.σ) ≤ 2 * P.T + f - P.prod * (2 / P.T + f / P.ell ^ 2) := by
  have ht := P.Tp
  have he := P.ell_pos
  have h : 1 < P.prod/P.ell^2 := (one_lt_div (sq_pos_of_pos he)).mpr P.ell_sq
  apply sub_nonneg.mp
  convert mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr h.le) using 1
  rw [← P.scale_prod]
  field_simp
  ring

private theorem cancel (F : P.Sheets) :
    P.A * P.defect = 2 * (P.T + P.ell) * (1 - P.σ) -
      (2 * P.T + (F.Q.b - 2 * P.Y) - P.prod * (2 / P.T + F.Q.d / F.Q.e - 2 / P.Y)) := by
  rw [F.front,F.last]
  have h : P.prod*(P.total/P.prod) = P.total := mul_div_cancel₀ _ P.prod_pos.ne'
  rw [P.prod_eq] at h ⊢
  unfold defect firstSlope lastSlope
  linear_combination 2*(1-P.σ)*P.Ap_eq - h +
    (2*P.ell*(1-P.σ)-(P.H+P.L+3-2*P.X-2*P.Y+P.u))*P.Ai_eq

/-- The necessary nonpositive defect at a fifth contact in cell four. -/
theorem defect_le (F : P.Sheets) (h : P.switched = false) : P.defect ≤ 0 := by
  obtain ⟨ha,hb⟩ := F.double h P.ell_pos P.ell₁ (P.ell_mass F)
  apply nonpos_of_mul_nonpos_right _ P.Ap
  rw [P.cancel F,hb]
  linarith only [P.estimate _ ha]

end
end SPR.N8.Chord44.Expanded
