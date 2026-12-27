import SPR.N9.LowJet.Margins

/-!
# The common negative comparison and its two strictly negative margins
-/
namespace SPR.N9.Plane.Data
noncomputable section

open LowJet
variable (P : Data)

/-- Conditions to be refuted by the four closed polynomial comparisons. -/
structure Three : Prop where
  e : P.E₀ < 0
  d : P.D₀ < 0
  rise : P.rising P.Z₀ (fun x => (P.h - x) * P.wave x)

namespace Tests
variable {P} (g : P.Tests)
include g

theorem three (h : P.h ≤ 1 / 2) (hp : P.p ≤ 3 / 2) : P.Three := by
  have he := g.Z_bound h hp
  have ht : P.θ < P.ξ := (div_lt_iff₀ (add_pos P.Tp P.pp)).mpr (g.ξbound h hp)
  refine ⟨g.Eneg h hp,sub_neg.mpr ?_,g.wave_rise
    (he.trans (P.theta_z.trans g.z_lower)) (g.offset h).le⟩
  exact he.trans ((mul_lt_mul_of_pos_left ht P.pp).trans_le
    (mul_le_mul_of_nonneg_right hp P.ξp.le))
end Tests
end
end SPR.N9.Plane.Data
