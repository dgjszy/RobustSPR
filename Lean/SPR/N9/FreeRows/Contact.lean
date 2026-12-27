import SPR.N9.FreeRows.Factors

/-!
# Six exact contact equations on the same translated chart
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def gain (b : Bool) := V.unit * V.C.lo * V.C.lead false b / (V.C.hi * V.C.lead true true)
abbrev G := V.gain false
abbrev g := V.gain true

def weight (b : Bool) := V.C.lead true b / V.C.lead true true
abbrev e := V.weight false

theorem gain_pos (b : Bool) : 0 < V.gain b :=
  div_pos (mul_pos (mul_pos V.up V.C.lop) (V.C.lead_pos _ _))
    (mul_pos V.C.hp (V.C.lead_pos _ _))

theorem ep : 0 < V.e := div_pos (V.C.lead_pos _ _) (V.C.lead_pos _ _)

theorem unit_weight : V.weight true = 1 := div_self (V.C.lead_pos _ _).ne'

theorem actual_ratio : V.θ * V.g = V.G := by
  have h := V.C.lead_pos false true
  unfold θ g G gain
  field_simp

theorem at_most : V.e ≤ 1 := by
  let D := V.C.ok.physical true
  have hh := D.top_eq
  exact (div_le_one D.gp).mpr (sub_nonneg.mp (hh.symm ▸ D.width.coeff 4))

/-- Signed readings, with no cancellation at a root. -/
def Touch (b f : Bool) (t : ℝ) : Prop :=
  V.gain b * V.three t * V.other b t + V.weight f * V.weak t * V.even f t = 0

theorem contact (b f : Bool) (t : ℝ) (hz : (V.C.sheet b f).eval t = 0) :
    V.Touch b f (V.coord t) := by
  rw [V.C.corner,eval_add,eval_mul,eval_mul] at hz
  have hh := V.C.hp
  have hl := V.C.lead_pos true true
  have eq : V.unit * (V.C.lo * V.three (V.coord t)) * (V.C.lead false b * V.other b (V.coord t)) +
      (V.C.hi * V.weak (V.coord t)) * (V.C.lead true f * V.even f (V.coord t)) = 0 := by
    rw [V.three_eq,V.other_eq,V.weak_eq,V.even_eq]
    linear_combination V.unit ^ 8 * hz
  unfold Touch gain weight
  field_simp
  convert eq using 1 <;> ring


end SPR.N9.FreeRate.View
end
