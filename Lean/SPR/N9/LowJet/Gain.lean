import SPR.N9.LowJet.Amounts

/-!
# Strict gain bound at the lower end of the p range
-/
namespace SPR.N9.Plane.Data
noncomputable section

open LowJet
variable (P : Data)

theorem cap_one : P.lam * (1 + P.p) * P.capΓ / P.T ≤ 1 := by
  have he : P.lam * (1 + P.p) < P.T₁ :=
    lt_of_mul_lt_mul_right (by rw [mul_comm P.T₁]; exact P.cost_one) P.Γp.le
  rw [div_le_one P.Tp]
  apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (mul_pos P.lp (add_pos one_pos P.pp)).le)
  rw [← mul_div_assoc,div_le_iff₀ P.T₁p,mul_comm P.T]
  exact mul_le_mul_of_nonneg_right he.le P.Tp.le

namespace Tests
variable {P} (g : P.Tests)
include g

theorem lowZ_pos (h : P.h ≤ 1 / 2) : 0 < P.lowZ :=
  div_pos (mul_pos P.pp (sub_pos.mpr ((g.LT h).trans
    (lt_mul_of_one_lt_left P.Tp P.η1)))) (add_pos P.pp (mul_pos P.ηp P.Tp))

theorem low_gap : P.Gap P.lowZ P.lowC := by
  apply P.line_gap (Z := P.lowZ) g.z_lower.le P.cap_one
  rw [lowC,add_assoc,← mul_add,show P.lowZ + P.L + (P.z - P.lowZ) = P.z + P.L by ring]
  exact g.line.le.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left P.cap_ge
      (mul_pos P.lp (add_pos one_pos P.pp)).le) P.Tp.le) (add_pos P.zp P.Lp).le) _)

theorem gain_at (h : P.h ≤ 1 / 2) (hp : P.p ≤ 3 / 2) {r : ℕ} (hr : r = 0 ∨ r = 1)
    (he : P.affordable (P.x ^ 3) (r / 4)) :
    6 * P.θ < 5 * P.Y := by
  have h₁ := (g.window h hp).covered hr
  change 0 ≤ raw P.T P.L P.p P.x P.capΓ (r / 4) at h₁
  rw [P.raw_eq] at h₁
  have h₂ := nonneg_of_mul_nonneg_left h₁
    (mul_pos (mul_pos P.Hp (pow_pos (add_pos P.pp P.xp) 2)) P.Fp)
  have hr' : 0 ≤ (r:ℝ) / 4 := by positivity
  have h₃ := g.low_gap.price (g.lowZ_pos h) hr' he
  have h₄ := mul_lt_mul_of_pos_right h₃ (add_pos P.Tp P.pp)
  have hc := (g.lowZ_pos h).trans g.low_gap.pos
  rw [θ,← mul_div_assoc,div_lt_iff₀ (add_pos P.Tp P.pp)]
  apply lt_of_mul_lt_mul_right _ (mul_pos (add_pos_of_pos_of_nonneg P.pp hr')
    (add_pos_of_pos_of_nonneg hc hr')).le
  linarith only [h₂,h₄]

/-- Equation (1658). Both parameter thresholds are closed on this side. -/
theorem gain (h : P.h ≤ 1 / 2) (hp : P.p ≤ 3 / 2) : 6 * P.θ < 5 * P.Y := by
  have hh : P.r ≤ 1 / 4 := by
    have hb : P.b * P.h < P.h ^ 2 := by
      rw [sq]; exact mul_lt_mul_of_pos_right P.bh P.hp
    exact (P.ra.trans g.small).le.trans (hb.le.trans (by nlinarith only [P.hp,h]))
  rcases g.ends P.crude hh with ht|ht
  · apply g.gain_at h hp (r := 0) (.inl rfl)
    simpa using! ht
  apply g.gain_at h hp (r := 1) (.inr rfl)
  simpa using! ht
end Tests
end
end SPR.N9.Plane.Data
