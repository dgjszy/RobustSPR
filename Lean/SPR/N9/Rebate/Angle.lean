import Mathlib.Tactic

/-!
# Expansion of the extra term in the central divided difference
-/
namespace SPR.N9.Rebate
noncomputable section

/-- Homogeneous of degree one in the directed root differences. -/
def extra (B H S C δ β : ℝ) :=
  (β - δ) * ((C - B) / (B + β)) * ((S - H) / (H + δ))

def tilt (B H D S C δ β : ℝ) :=
  (D - B) / (S - B) * ((1 - H) / (C - H)) * (C - S + extra B H S C δ β)

theorem extra_eq {B H S C δ β : ℝ} (hd : 0 < δ) (hb : δ < β) :
    (1 - (1 + δ) / (1 + β)) * (1 / (1 + δ)) *
      ((C - B) / (1 - (1 + δ) / (1 + β) * (1 / (1 + δ)) * (1 - B))) *
      ((S - H) / (1 - 1 / (1 + δ) * (1 - H))) = extra B H S C δ β := by
  have hp := hd.trans hb
  have h₁ : 1 - (1 + δ) / (1 + β) * (1 / (1 + δ)) * (1 - B) =
      (B + β) / (1 + β) := by field_simp; ring
  have h₂ : 1 - 1 / (1 + δ) * (1 - H) = (H + δ) / (1 + δ) := by field_simp; ring
  rw [h₁,h₂,extra,div_div_eq_mul_div,div_div_eq_mul_div]
  field_simp
  ring

end
end SPR.N9.Rebate
