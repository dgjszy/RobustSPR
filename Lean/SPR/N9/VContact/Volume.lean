import SPR.N9.Rebate.Descent

/-!
# Dimensionless lower bound on the actual odd ratio
-/
namespace SPR.N9.Residues.Row
noncomputable section
open Normal Polynomial SplitGain Bend SPR.General
variable (L : Row)

def lag := L.x L.ξ - L.x L.η

theorem lag_pos : 0 < L.lag := sub_pos.mpr (L.xηb.trans L.xbξ)
theorem high_pos : 0 < L.H₁.eval L.a := L.ok.first true true (L.ab.trans L.bξ)

/-- Keep the true amplitude, independently of the secant model. -/
theorem volume_value :
    L.H₁.eval L.a * (L.x L.η / L.x L.ξ * (1 + L.lag)) < L.H.eval L.a := by
  refine lt_of_eq_of_lt ?_ L.volume
  have h : L.scale * L.raw L.A = 1 := (L.x_eq L.A).symm.trans L.x_A
  have ha : L.scale = 1 / L.raw L.A := (eq_div_iff L.yaA.ne').mpr h
  have hh : L.H₁.eval L.a =
      L.raw L.ξ * L.raw L.A * L.raw L.N * L.raw L.W₄ * L.H₁.eval L.q :=
    L.high_gain L.a
  rw [hh,lag,L.x_eq,L.x_eq,ha]
  have := L.yaA
  have := L.yaη.trans L.yηξ
  field_simp
  ring

end
end SPR.N9.Residues.Row
