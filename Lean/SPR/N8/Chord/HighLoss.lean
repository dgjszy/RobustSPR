import SPR.N8.Chord.Tests
import SPR.N8.Chord.Targets

/-!
# First-order replacements in the large-ratio branch

The width may have a nonzero cubic term. The estimate 3w ≤ (A-1)v
coming from its ordinary coefficients pays for its extra reverse slope.
-/

namespace SPR.N8.Back.Expanded

noncomputable section

variable (P : Expanded)

theorem first_eq :
    P.firstSlope = forward P.A P.T P.H P.L P.X P.R - (P.v + P.w) := by
  unfold firstSlope forward R
  ring

theorem last_eq :
    P.lastSlope = backward P.A P.T P.H P.L P.X P.R - (P.v + 2 * P.w) / P.R := by
  unfold lastSlope backward ν Layout.invA
  have he : P.u+2*P.v+3*P.w = P.R-1+(P.v+2*P.w) := by unfold R; ring
  rw [he]
  ring

theorem mass_small (h : 1 ≤ P.ratio) : P.A * P.massRoot < P.R := by
  apply lt_of_le_of_lt _ P.J_small
  rw [← P.J_eq]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right P.massp.le h) P.Ap.le

theorem jet_bound (h : 1 ≤ P.ratio) :
    P.massRoot * ((P.v + 2 * P.w) / P.R) ≤ P.v + P.w := by
  have hv := P.vp
  have hw := P.wp
  have h₁ : P.v+2*P.w ≤ P.A*(P.v+P.w) := by
    linarith only [P.mix,hw,le_mul_of_one_le_left hw P.oneA.le]
  rw [← mul_div_assoc,div_le_iff₀ P.Rp]
  linarith only [mul_le_mul_of_nonneg_left h₁ P.massp.le,
    mul_le_mul_of_nonneg_right (P.mass_small h).le (add_nonneg hv hw)]

/-- The sum increases strictly beyond its boundary value at T. -/
theorem total_lt : P.T + P.prod / P.T < P.total := by
  have h := P.SY.trans P.YT
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ P.Tp,total,prod]
  linarith only [mul_pos (sub_pos.mpr P.TB) (sub_pos.mpr h)]

theorem delta_eq :
    P.delta * (P.T + P.prod / P.T - P.Y - P.prod / P.Y) =
      (1 - P.Y) * (P.L - P.Y) / P.Y * (1 - P.prod / P.T / P.Y) := by
  have ht := P.Tp
  have hy := P.Yp
  rw [delta,← P.factor_eq]
  field_simp
  ring

/-- In the high branch the rational test must be strictly negative. -/
theorem high_lt (F : P.Sheets) (hs : P.switched = true) (h : 1 + P.delta ≤ P.ratio) :
    high P.A P.T P.H P.L P.X P.Y P.R P.prod P.ratio < 0 := by
  have h₁ : 1 ≤ P.ratio := by linarith only [h,P.deltap]
  have h₂ : 0 ≤ P.ratio-1-P.delta := by linarith only [h]
  have h₃ := mul_le_mul_of_nonneg_left P.total_lt.le h₂
  have h₄ := P.core_lt F hs
  rw [core,M,P.first_eq,P.last_eq] at h₄
  rw [high,P.mass_eq,← P.delta_eq]
  linarith only [h₃,h₄,P.jet_bound h₁]

end
end SPR.N8.Back.Expanded
