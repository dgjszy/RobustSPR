import SPR.N9.Neg66.Signed

/-!
# A single polynomial for the full even width, including its constant term
-/
namespace SPR.N9.Neg66
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone Cross.Split Short66

section
variable {A : Type} [Add A] [Sub A] [Mul A] [Pow A ℕ] [NatCast A]

def bound (v : A) :=
  let d := N 14+N 21*v
  N 53*(N 9+N 13*v)*(N 120-d)^3*N 8*(N 230400)^2 -
    N 270*(N 240+d)^3*(N 230400+d^2)^2

end

theorem bound_check : Good (project 1 (bound (.var 0 : Expr))) :=
  Radix.sound (n := 1) (by decide +kernel)

def cap (v : ℝ) := 7/40*(2/3+v)
def phi (v : ℝ) := 9+13*v

theorem charge {v : ℝ} (hp : 0 < v) (hv : v ≤ 1) :
    270*(1+cap v/2)^3*(1+(cap v)^2/16)^2 ≤ 53*phi v*(1-cap v)^3 := by
  have hh : 0 ≤ bound v :=
    cube (n := 1) bound_check (fun _ => v) (fun _ => hp.le) (fun _ _ => hv)
  norm_num [bound,N] at hh
  unfold phi cap
  linarith only [hh]

end
end SPR.N9.Neg66
