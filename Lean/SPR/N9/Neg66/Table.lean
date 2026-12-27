import SPR.N9.Neg66.Origin

/-!
# One cubic box controls the high-pole fraction for every physical origin
-/
namespace SPR.N9.Neg66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

section
variable {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] [NatCast A]

def up (q : A) := q*(N 1+q)
def bot (q : A) := N 1+q+N 2*q^3

def limit (q : A) :=
  N 2*bot q*(N 3*(N 1+q)-N 5*q*(N 1-q))-N 9*(N 1+q)*up q

def test (q z v : A) :=
  let r := N 1+q
  let e := bot q-up q
  let w := z*q*(N 1-q)*(N 2+N 3*v)
  let h := (N 1-q)*(r-z*q)
  (N 5*q*z+N 3*v*h)*e*(N 3*r*e-bot q*w)-N 10*h*w*up q*bot q

end

def unit := limit (.var 0 : Expr)
def line := test (.var 0 : Expr) (.var 1) (.var 2)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1000000 in
-- q is the pole coordinate. z parametrizes the allowed price t.
theorem check : Good (project 1 (pad unit 0 14)) ∧
    Good (project 3 (pad line 0 34)) := by
  exact ⟨Radix.sound (n := 1) (by decide +kernel),Radix.sound (n := 3) (by decide +kernel)⟩

end
end SPR.N9.Neg66
