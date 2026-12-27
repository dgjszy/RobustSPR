import SPR.N9.PeakCone.Region

/-!
# Integer forms for the two probes at a tail maximum
-/
namespace SPR.N9.PeakCone
noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def den (a e : R) := N 5*a + N 8*e
def slope (m : ℕ) (e : R) := N (m-1) - e
def bend (m : ℕ) (a e : R) := N (m*(m-1)/2) - e*(N (m-1)+a)
def total (m : ℕ) (a e l : R) := bend m a e + l*slope m e
def probe (m : ℕ) (a e : R) := N 64*e*(den a e-N 5)^m

def gap (m : ℕ) (a e l : R) :=
  N 15*a^2*(den a e+N 5*l)*den a e^m - N 5*probe m a e*total m a e l

def limit (m : ℕ) (a e : R) :=
  N 15*a^2*den a e^m - probe m a e*slope m e

def rising (m : ℕ) (a e : R) := slope m e*den a e-N 5*bend m a e

def future (m : ℕ) (a e l : R) :=
  let h := N 3*(N 5+l*den a e)*den a e^m
  let B := probe m a e*(slope m e+l*bend m a e)
  (N 1+N 2*l*slope 4 e)*(a*h-N 2*l*(B-a^2*h)) -
    N 4*a*l*(N 1+N 2*a*l)^2*(slope 4 e+l*bend 4 a e)*h

def cost (a e l : R) :=
  let v := total 4 a e l
  let q := a^2*(l+N 1+e)+(a-e)*v
  let p := a+e
  q*((p+l)^2-N 3*(p-N 1)^2)-(v-a^2)*(p-N 1)^3

def mix (a e : R) :=
  let z := den a e
  let y := z-N 5
  gap 3 a e (N 10)*N 27*a*y-N 15*z^3*(z+N 50)*N 44*(a-N 1)^3*
    (y*total 4 a e (N 10)-z*total 3 a e (N 10))

def alone (a e : R) := N 27*a^3 - N 44*(a-N 1)^3*total 4 a e (N 10)
end

inductive Test where
  | fixed (m l : ℕ)
  | infinity (m : ℕ)
  | improving (m : ℕ)
  | shifted (m : ℕ)
  | last
  | mixed
  | pure

def Test.read {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]
    (j : Test) (a e l : R) : R :=
  match j with
  | .fixed m k => gap m a e (N k)
  | .infinity m => limit m a e
  | .improving m => rising m a e
  | .shifted m => future m a e l
  | .last => cost a e l
  | .mixed => mix a e
  | .pure => alone a e

def Test.pass (j : Test) (A E : Range) (L : Range := ⟨0,0,1⟩) :=
  checked A E L (j.read (.var 0 : Expr) (.var 1) (.var 2))

theorem Test.sound {j : Test} {A E L : Range} (h : j.pass A E L)
    {a e l : ℝ} (ha : A.Has a) (he : E.Has e) (hl : L.Has l) :
    0 ≤ j.read a e l := by
  have hc := certified h ha he hl
  cases j <;> simpa only [Test.read,mix,cost,alone,future,rising,limit,gap,probe,
    total,slope,bend,den,N,value,args] using hc

end
end SPR.N9.PeakCone
