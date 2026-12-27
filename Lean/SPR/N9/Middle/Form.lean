import SPR.N9.LowJet.Transfer

/-!
# One polynomial comparison for the twelve two-scale cells
-/
namespace SPR.N9.Middle
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Narrow.Price


section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def g₁ (B u i j : R) := (B * j + u * i) ^ 2
def g₀ (x B u i j : R) := g₁ B u i j - (N 1 - x) * (B * j) ^ 2
def den (x B u m : R) := (N 1 + u) * (B + u) * (u + m * B * x) ^ 3
def num (x B u m : R) := x * (x + u) * (x * B + u) * (u + m * B) ^ 3

/-- The first divided difference, keeping the factor u. -/
def quotient (x B u m : R) :=
  let L := u + m * B * x
  let M := u + m * B
  den x B u m + x * (((B + u) + B * (x + u)) * L ^ 3 -
    (x + u) * (x * B + u) * (m * B) * (M ^ 2 + M * L + L ^ 2))

def base (x B u i j : R) :=
  (x * g₁ B u i j + (N 1 + u) * g₀ x B u i j) * j * (B + u) ^ 2

def subtract (B u y i j : R) :=
  (B * j + u * i) * B * (N 1 + u * y) * g₁ B u i j

def price (x B u m y n d l F Z C : R) :=
  g₀ x B u n d * d * (Z + l * F) * ((x + l) * quotient x B u m + den x B u m) -
    n * g₁ B u n d * y * quotient x B u m * (x + l) * (C + l * F)

def angle (B u m r F Z C : R) :=
  m * (r ^ 2 * (N 1 - m) * (N 1 - B * m) - (N 1 - r) ^ 2) * (B * C + u * F) *
      (Z + u * F) - u * (C - Z) * F * (N 1 - B * m) * (N 1 - m * r) ^ 2

def total (endOne right : Bool) (x B u m r n d α β : R) :=
  let i := if endOne then N 1 else n
  let j := if endOne then N 1 else d
  let l := if right then u else N 0
  let f := if right then N 1 else x
  let y := m * r ^ 2
  let F₀ := base x B u i j
  let F := (N 1 + u) * F₀
  let Z₀ := x * (F₀ - (x + u) * subtract B u y i j)
  let Z := (N 1 + u) * Z₀
  let C := x * F + (N 1 - x) * (Z₀ + u * F₀)
  j * α * price x B u m y n d l F Z C + f * d * β * angle B u m r F Z C
end
end
end SPR.N9.Middle
