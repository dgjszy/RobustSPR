import SPR.N9.PairCone.Unit

/-!
# A positive unit and five nonnegative gaps
-/
namespace SPR.N9.PairCone
noncomputable section

/-- c = γ − Y, D = Y − i. The remaining gaps run from γ to q. -/
structure Gaps where
  c : ℝ
  D : ℝ
  t : ℝ
  w : ℝ
  r : ℝ
  j : ℝ
  cp : 0 < c
  Dp : 0 < D
  tp : 0 < t
  wp : 0 < w
  rp : 0 < r
  jp : 0 < j
  cap : 2*(r+j) < c+2*(t+w)

namespace Gaps
variable (P : Gaps)

theorem checked (l : Lane) (b f : Bool) {I : ℝ} (hi : 0 ≤ I) :
    0 ≤ raw l b f P.c P.D P.t P.w P.r P.j I := by
  have hc := P.cp
  have h := normalized l b f (div_pos P.Dp hc).le (div_pos P.tp hc).le
    (div_pos P.wp hc).le (div_pos P.rp hc).le (div_pos P.jp hc).le (div_nonneg hi hc.le)
    (by field_simp; linarith only [P.cap])
  have he := mul_nonneg (pow_pos hc (degree l f)).le h
  rwa [← homogeneous,mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',
    mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne',mul_div_cancel₀ _ hc.ne'] at he

end Gaps

end
end SPR.N9.PairCone
