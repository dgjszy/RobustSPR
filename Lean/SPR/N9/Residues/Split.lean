import SPR.N9.Residues.TrueSigns
import SPR.N9.Residues.Jet

/-!
# Two reductions modulo the very same P
-/
namespace SPR.N9.Residues
noncomputable section

open Normal Polynomial SPR.General.RadiusBound

namespace Row
variable (L : Row)

def lowF := Polynomial.C (L.F₁.coeff 4) *
  left L.π * left L.γ * left L.δ
def lowH := Polynomial.C (L.H.coeff 4) *
  left L.B * left L.L₃ * left L.o
def lowX := Polynomial.C (L.X.coeff 4) *
  right L.r * left L.s * left L.h * left L.l
def lowC := Polynomial.C (L.C.coeff 4) *
  left L.c * left L.d * left L.j * left L.z

theorem lowF_eq : L.F₁ = left L.ρ * L.lowF := by
  have h := Shift.factor (L.ok.z_order false true).injective (L.ok.edge false true)
    (L.ok.root false true)
  rw [nodeProduct,Fin.prod_univ_four] at h
  change L.F₁ = Polynomial.C (L.F₁.coeff 4) *
    (right L.ρ * right L.π * right L.γ * right L.δ) at h
  unfold lowF
  conv_lhs => rw [h]
  unfold right left
  ring

theorem lowH_eq : L.H = left L.η * L.lowH := by
  have h := Shift.factor (L.ok.z_order true false).injective (L.ok.edge true false)
    (L.ok.root true false)
  rw [nodeProduct,Fin.prod_univ_four] at h
  change L.H = Polynomial.C (L.H.coeff 4) *
    (right L.η * right L.B * right L.L₃ * right L.o) at h
  unfold lowH
  conv_lhs => rw [h]
  unfold right left
  ring

theorem lowX_eq : L.X = -L.lowX := by
  have h := Shift.factor (L.ok.w_order false).injective (L.ok.deg false)
    (L.ok.w_zero false)
  rw [nodeProduct,Fin.prod_univ_four] at h
  change L.X = Polynomial.C (L.X.coeff 4) *
    (right L.r * right L.s * right L.h * right L.l) at h
  unfold lowX
  conv_lhs => rw [h]
  unfold right left
  ring

theorem lowC_eq : L.C = L.lowC := by
  have h := Shift.factor (L.ok.w_order true).injective (L.ok.deg true)
    (L.ok.w_zero true)
  rw [nodeProduct,Fin.prod_univ_four] at h
  change L.C = Polynomial.C (L.C.coeff 4) *
    (right L.c * right L.d * right L.j * right L.z) at h
  unfold lowC
  conv_lhs => rw [h]
  unfold right left
  ring

def squarePart := L.lowX * L.lowF * L.lowF * L.W
def jointPart := L.lowX * L.lowF * L.lowH * L.E
def oddPart := Polynomial.X * L.lowC * L.lowF * L.lowH * L.W

theorem first_reduction : L.compare =
    left L.ρ * left L.ρ * L.squarePart + left L.ρ * left L.η * L.jointPart +
      (L.H₁ * (L.F + L.F₁)) * L.P := by
  rw [compare,squarePart,jointPart,show L.W = L.H₁ - L.H from rfl,
    show L.E = L.F₁ - L.F from rfl,
    show L.P = L.X * L.F₁ + Polynomial.X * L.C * L.H from rfl,
    show L.Q = L.X * L.F + Polynomial.X * L.C * L.H₁ from rfl,
    L.lowX_eq,L.lowF_eq,L.lowH_eq]
  ring

theorem second_reduction : L.compare =
    (left L.ρ * left L.η) * (L.jointPart + L.oddPart) +
      (L.F * L.H₁ + L.F₁ * L.H) * L.P := by
  rw [compare,oddPart,jointPart,show L.W = L.H₁ - L.H from rfl,
    show L.E = L.F₁ - L.F from rfl,
    show L.P = L.X * L.F₁ + Polynomial.X * L.C * L.H from rfl,
    show L.Q = L.X * L.F + Polynomial.X * L.C * L.H₁ from rfl,
    L.lowX_eq,L.lowF_eq,L.lowH_eq,L.lowC_eq]
  ring

end Row
end
end SPR.N9.Residues
