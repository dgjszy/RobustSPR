import SPR.N8.Window445.Dual

/-!
# A polynomial bound with a supplied lower estimate for the cube root
-/

namespace SPR.N8.Window445

noncomputable section

open Scale44 Shared44 Projection445

namespace Sample

variable {P : Profile} (S : Sample P)

theorem u1 : S.u < 1 := sub_lt_self _ (mul_pos S.bp P.G.kp)

/-- The error after clearing denominators has a double zero at u=c. -/
theorem cube {d c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : c ^ 3 ≤ d) :
    S.value d ≤ (1 - c) ^ 3 / S.β ^ 2 := by
  have hx := sub_nonneg.mpr hc'
  have hu := S.up
  have hv := sub_pos.mpr S.u1
  have he := S.bp
  have hh : (1 - S.u) ^ 2 * (S.u ^ 2 - d) ≤ (1 - c) ^ 3 * S.u ^ 2 := by
    linear_combination (1 - S.u) ^ 2 * hd +
      (S.u - c) ^ 2 * (mul_nonneg hu.le hv.le) +
      (S.u - c) ^ 2 * (mul_nonneg hx hu.le) +
      (S.u - c) ^ 2 * (mul_nonneg hc hv.le)
  rw [show 1 - S.u = S.β * P.G.k by unfold u; ring] at hh
  unfold value
  field_simp
  linarith only [hh]

/-- A cubic test controls the projection for either sign of U. -/
theorem project_cube (H : S.Valid) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hd : c ^ 3 ≤ S.D₁) :
    2 * max P.ξ 0 ≤ S.β * P.G.v + S.factor * ((1 - c) ^ 3 / S.β ^ 2) :=
  S.projection H (div_nonneg (pow_nonneg (sub_nonneg.mpr hc') _) (sq_nonneg _))
    (S.cube hc hc' hd)

/-- The same bound at the larger, terminal-adjusted debit. -/
theorem dual_cube (H : S.Valid) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hd : c ^ 3 ≤ S.debit) :
    (1 - S.Y) * P.M ^ 2 ≤ P.lam₀ * P.late * (P.M + P.G.U) +
      (1 - S.Y) * P.M ^ 2 * (S.factor * ((1 - c) ^ 3 / S.β ^ 2)) :=
  S.dual H (div_nonneg (pow_nonneg (sub_nonneg.mpr hc') _) (sq_nonneg _))
    (S.cube hc hc' hd)

end Sample

end
end SPR.N8.Window445
