import SPR.N9.Chord12.Ratio
import SPR.N9.Twelve.High

/-!
# The six early ratios are smallest at the middle reading
-/
namespace SPR.N9.Twelve.Frame
noncomputable section

open SPR.N8 SPR.N9.Chord12
variable (D : Frame)

def early (t : ℝ) :=
  ratio D.a D.ρ t * ratio D.a D.η t * ratio D.b D.c t *
  ratio D.b D.π t * ratio D.i D.d t * ratio D.k D.β t

def late := price D.α D.m D.n D.γ D.ν D.j D.δ

theorem τa : D.τ < D.a := D.τr.trans D.ra
theorem τb : D.τ < D.b := D.τa.trans (D.aρ.trans (D.ρη.trans D.ηb))
theorem τi : D.τ < D.i := D.τb.trans (D.bc.trans (D.cπ.trans D.πi))
theorem πx : D.π < D.x := D.πi.trans (D.id'.trans D.dx)
theorem bx : D.b < D.x := D.bc.trans (D.cπ.trans D.πx)
theorem ax : D.a < D.x := D.aρ.trans (D.ρη.trans (D.ηb.trans D.bx))
theorem τx : D.τ < D.x := D.τa.trans D.ax
theorem xz : D.x < D.z := D.xβ.trans (D.βk.trans D.kz)
theorem mn : D.m < D.n := D.mj.trans (D.jδ.trans D.δn)
theorem xγ : D.x < D.γ := D.xβ.trans (D.βk.trans D.kγ)

theorem early_min : Track D.τ D.x D.z D.early := by
  have h₁ := Track.same D.τa D.aρ (D.ρη.trans (D.ηb.trans D.bx)) D.xz
  have h₂ := Track.same D.τa (D.aρ.trans D.ρη) (D.ηb.trans D.bx) D.xz
  have h₃ := Track.same D.τb D.bc (D.cπ.trans D.πx) D.xz
  have h₄ := Track.same D.τb (D.bc.trans D.cπ) D.πx D.xz
  have h₅ := Track.same D.τi D.id' D.dx D.xz
  have h₆ := Track.across D.τx D.xβ D.βk D.kz
  exact ((((h₁.mul h₂).mul h₃).mul h₄).mul h₅).mul h₆

end
end SPR.N9.Twelve.Frame
