import SPR.N9.Separated.Limit
import SPR.N9.Separated.Template

/-!
# Six actual rows for both orientations
-/

namespace SPR.N9.Separated

noncomputable section

open Polynomial General General.WideBoxes General.RadiusBound General.Interface Set Filter
open scoped Topology

variable {K : RawBox 9} {c d b : ℝ[X]}

def edge (u v : Bool) : Fin 6 → ℝ :=
  ![if u then 14399000 else 1000,
    if v then 2246399000 else 201501000,
    15600000,201600000,
    if u then 1200000 else 100000,
    if v then 1200000 else 100000]

private theorem member (u v : Bool) : edge u v ∈ Icc inner.lower inner.upper := by
  constructor <;> intro i <;> cases u <;> cases v <;> fin_cases i <;>
    norm_num [inner,lo5,hi5,edge]

private theorem e₀ (u v : Bool) : edge u v 0 = if u then 14399000 else 1000 := rfl
private theorem e₁ (u v : Bool) : edge u v 1 = if v then 2246399000 else 201501000 := rfl
private theorem e₂ (u v : Bool) : edge u v 2 = 15600000 := rfl
private theorem e₃ (u v : Bool) : edge u v 3 = 201600000 := rfl
private theorem e₄ (u v : Bool) : edge u v 4 = if u then 1200000 else 100000 := rfl
private theorem e₅ (u v : Bool) : edge u v 5 = if v then 1200000 else 100000 := rfl

set_option maxHeartbeats 1400000 in
-- The five zero coordinates are deduced directly from the same six rational tests.
/-- This works on the whole five-dimensional real vector space. -/
theorem hard : Hard inner := by
  intro b hb
  have h₁ := hb _ (member false false) (1 / 100) (by norm_num)
  have h₂ := hb _ (member true false) (99 / 100) (by norm_num)
  have h₃ := hb _ (member true true) (601 / 50) (by norm_num)
  have h₄ := hb _ (member false true) 90 (by norm_num)
  have h₅ := hb _ (member false true) 400 (by norm_num)
  have h₆ := hb _ (member true false) 1 (by norm_num)
  norm_num [localTest,e₀,e₁,e₂,e₃,e₄,e₅] at h₁ h₂ h₃ h₄ h₅ h₆
  funext i
  fin_cases i <;> change _ = (0 : ℝ) <;> linarith! only [h₁,h₂,h₃,h₄,h₅,h₆]

end
end SPR.N9.Separated
