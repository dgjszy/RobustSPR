import SPR.N9.Secant.Physical
import SPR.N9.Pencil.Close

/-!
# The strict secant estimate (1919) at the actual maximum and the fifth row
-/

namespace SPR.N9.Secant

noncomputable section

open Pencil Split

variable {M : Face} (p : Peak M)

/-- Intercept of the full two-pair product before discarding the lower correction. -/
def Peak.fullCut := cut p.x (y M) ((low M).full p.x) ((low M).full (y M))

/-- Intercept with only the essential three numerator factors. -/
def Peak.coreCut := cut p.x (y M) ((low M).core p.x) ((low M).core (y M))

/-- All strict inequalities, for every choice among tied extremal rows. -/
theorem Peak.chain :
    max ((1 - (low M).r) * (low M).Z) ((1 - (low M).r) * (low M).W) <
      (low M).floor ∧
    (low M).floor < p.coreCut ∧ p.coreCut < p.fullCut ∧
    p.fullCut < Middle.inverseMax M := by
  have hu : y M ≤ 1 := (small M _).le
  exact ⟨(low M).edge, (low M).tangent p.xp p.gap hu, (low M).improve p.xp p.gap hu,
    p.bound⟩

/-- Uniform bound with the two row indices eliminated. -/
theorem strict (M : Face) : (low M).floor < Middle.inverseMax M := by
  obtain ⟨p⟩ := exists_peak M
  obtain ⟨-, h, a, b⟩ := p.chain
  exact h.trans (a.trans b)

/-- The same inverse maximum has to meet both the low secant and the
upper bound obtained from the four physical reciprocal rows. -/
theorem budget (M : Face) : (low M).floor * (17 / 12) < Middle.cost M :=
  (mul_lt_mul_of_pos_right (strict M) (by norm_num : (0 : ℝ) < 17 / 12)).trans
    (Middle.both M).2.1
end
end SPR.N9.Secant

