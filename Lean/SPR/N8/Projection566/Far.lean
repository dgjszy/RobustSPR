import SPR.N8.Projection566.Arc

/-!
# Inverting the chord bound at the lower endpoints
-/

namespace SPR.N8.Projection566

noncomputable section

open Corridor566

namespace Profile

variable (P : Profile)

/-- An upper bound for σ ε using only lower bounds for g and q. -/
theorem far {g q : ℝ} (hg : 1 ≤ g) (hl : g ≤ P.g) (hq : 0 ≤ q) (hm : q ≤ P.q) :
    P.arc < (1 - √(g * q))^2 / (1 - q) := by
  have ht := hm.trans_lt P.q1
  have hv := (Real.sqrt_lt_sqrt P.qp.le P.q1).trans_eq Real.sqrt_one
  have hw := (Real.sqrt_lt_sqrt hq ht).trans_eq Real.sqrt_one
  have hu := Real.sqrt_le_sqrt hm
  have hs := sub_pos.mpr P.root_lt
  have ha := Real.sqrt_nonneg q
  have hb := Real.sqrt_nonneg P.q
  have hc := Real.sqrt_le_sqrt hl
  have hd : 1 ≤ √g := Real.one_le_sqrt.mpr hg
  have he : P.edgeRoot ≥ √g * √q := mul_le_mul hc hu ha (Real.sqrt_nonneg _)
  have h₁ : (1 - P.edgeRoot) * (1 - √q) ≤ (1 - √g * √q) * (1 - √P.q) := by
    unfold edgeRoot
    linarith only [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hb (sub_nonneg.mpr hw.le)),
      mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hu)]
  have h₂ : (1 - P.edgeRoot) * (1 + √q) ≤ (1 - √g * √q) * (1 + √P.q) :=
    mul_le_mul (sub_le_sub_left he _) (by gcongr) (by positivity)
      (sub_nonneg.mpr (he.trans P.root_lt.le))
  have he' := mul_le_mul h₁ h₂ (by positivity)
    (mul_nonneg (sub_nonneg.mpr (he.trans P.root_lt.le)) (sub_nonneg.mpr hv.le))
  have h₃ : P.arc < (1 - P.edgeRoot)^2 / (1 - P.q) :=
    (lt_div_iff₀ (sub_pos.mpr P.q1)).mpr P.arc_bound
  apply h₃.trans_le
  rw [Real.sqrt_mul (zero_le_one.trans hg),
    div_le_div_iff₀ (sub_pos.mpr P.q1) (sub_pos.mpr ht)]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (1 - √g * √q), ← sq, ← sq (1 - √g * √q),
    show (1 - √q) * (1 + √q) = 1 - q by linarith only [Real.sq_sqrt hq],
    show (1 - √P.q) * (1 + √P.q) = 1 - P.q by linarith only [Real.sq_sqrt P.qp.le]] at he'
  exact he'

end Profile

end
end SPR.N8.Projection566
