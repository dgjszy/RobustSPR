import SPR.N8.Five.Roots

/-!
# The six monomial readings needed for the final quadratic form
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Price

/-- Index j gives the reading on t^(3-j) in the slow case, on t^(2-j)
in the fast case. The common positive factor is z²/(1-z). -/
def q (b : Bool) (z k : ℝ) : ℕ → ℝ
  | 0 => if b then 0 else -(1+z)-k*(1-z)
  | 1 => if b then z*k*(1-z) else 0
  | 2 => if b then (-2+k)*z^2*(1)-2*k*z^2+z*k else 0
  | 3 => if b then (-3+k)*z^2*(1+z)-3*k*z^2+z*k else (-2+k)*z^2*(1)-1*k*z
  | 4 => if b then (-4+k)*z^2*(1+z+z^2)-4*k*z^2+z*k else (-3+k)*z^2*(1+z)-2*k*z
  | 5 => if b then (-5+k)*z^2*(1+z+z^2+z^3)-5*k*z^2+z*k else (-4+k)*z^2*(1+z+z^2)-3*k*z
  | 6 => if b then (-6+k)*z^2*(1+z+z^2+z^3+z^4)-6*k*z^2+z*k
      else (-5+k)*z^2*(1+z+z^2+z^3)-4*k*z
  | _ => 0

/-- Value at the reference height m/h = 1. -/
def A (b : Bool) (z w k : ℝ) (i : Fin 5) :=
  -w * q b z k i + (1 + w) * q b z k (i.val + 1) - q b z k (i.val + 2)

/-- Linear coefficient in m/h − 1. -/
def B (b : Bool) (z w k : ℝ) (i : Fin 5) := -w*q b z k i+q b z k (i.val+1)

def row (b : Bool) (z w k γ : ℝ) (i j : Fin 5) :=
  (γ + (j.val : ℝ)) * A b z w k i + B b z w k i+
    (γ + (i.val : ℝ)) * A b z w k j + B b z w k j

def total (x y : ℝ) := x+y+1
def last (x y : ℝ) := (x+y)/total x y
def small (x y : ℝ) := x/total x y

def mix (b : Bool) (x y t : ℝ) :=
  if b then 4 * t / (1 + t) else (x / y - (x + y) + 3 * t) / (1 + t)

def slope (b : Bool) (x y : ℝ) :=
  if b then total x y / (1 + y) else 2 * total x y / (5 * x) + x / (1 + y)

end Price

end
end SPR.N8.Tail56
