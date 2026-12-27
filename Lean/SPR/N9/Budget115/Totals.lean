import SPR.N9.Budget115.Signs

/-!
# Eleven charges on the same pair of marked readings
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 Budget115
variable (D : Frame)

def toll := Budget115.price D.τ D.x
def nearSum := D.toll D.a D.ρ + D.toll D.a D.η + D.toll D.b D.c +
  D.toll D.b D.π + D.toll D.i D.d + D.toll D.k D.β

def farSum (p : ℝ) := D.toll D.α 0 + D.toll D.m D.γ + D.toll D.m D.ν +
  D.toll D.n D.δ + D.toll p D.j

theorem near_bill : Bill D.τ D.x D.early D.nearSum := by
  have h₁ := Bill.inside D.τa D.aρ (D.ρη.trans (D.ηb.trans D.bx))
  have h₂ := Bill.inside D.τa (D.aρ.trans D.ρη) (D.ηb.trans D.bx)
  have h₃ := Bill.inside D.τb D.bc (D.cπ.trans D.πx)
  have h₄ := Bill.inside D.τb (D.bc.trans D.cπ) D.πx
  have h₅ := Bill.inside D.τi D.id' D.dx
  have h₆ := Bill.right D.τx D.xβ D.βk
  exact ((((h₁.mul h₂).mul h₃).mul h₄).mul h₅).mul h₆

def pool (p t : ℝ) := D.reserve t*((D.j-t)/(p-t))

theorem far_bill {p : ℝ} (hv : D.ν < D.m) (hj : D.j < p) :
    Bill D.τ D.x (D.pool p) (D.farSum p) := by
  have hn := D.xγ.trans D.γν
  have h₁ := Bill.past D.τx D.αp D.ατ
  have h₂ := Bill.down D.τx D.xγ (D.γν.trans hv)
  have h₃ := Bill.down D.τx hn hv
  have h₄ := Bill.down D.τx (hn.trans D.νδ) D.δn
  have h₅ := Bill.down D.τx (hn.trans (hv.trans D.mj)) hj
  exact (((h₁.mul h₂).mul h₃).mul h₄).mul h₅

end
end SPR.N9.Twelve.Frame
