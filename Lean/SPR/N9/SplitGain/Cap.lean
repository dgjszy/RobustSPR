import SPR.N9.Cross.Cone

/-!
# Seven exact coefficient comparisons for the two-thirds threshold
-/

namespace SPR.N9.SplitGain

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross Cross.Cone Cross.Split

namespace Cap

section
variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def m (a t : R) := a * (N 1 - t)
def B (a t x w : R) := (N 1 + w) * (N 1 + m a t) - t * m a t * x
def Y (a t x : R) := t * m a t ^ 2 * x
def b (a t x w : R) := x * B a t x w - Y a t x
def T (a t x w : R) := (N 1 + m a t) * (N 1 + a * t) * (a * t * B a t x w + b a t x w)
def D (a t x w : R) :=
  (N 1 - x) * (N 2 + a + w) * (a * t * B a t x w + b a t x w) +
    (N 1 + w + a * t) * (a + x) * b a t x w
def J (a t x w : R) := (B a t x w - Y a t x) * D a t x w - (N 1 - x) * B a t x w * T a t x w
def C (a t x w : R) := a * t * m a t * (N 1 + w) * (m a t + x)

def H₀ (a t x w : R) := b a t x w * J a t x w - Y a t x ^ 2 * D a t x w

def H₁ (a t x w : R) :=
  (a + x) * (N 1 - x) * J a t x w * T a t x w - C a t x w * D a t x w * (T a t x w - D a t x w)

def H₂ (a t x w : R) :=
  (a + x) * b a t x w * J a t x w * (N 1 + m a t + w) -
    C a t x w * (N 1 + w) ^ 2 * m a t * ((N 1 + m a t) * D a t x w - (N 1 - x) * T a t x w)

end

def test (f : Expr → Expr → Expr → Expr → Expr) :=
  f (.var 0) (.var 1) (.var 2) (.var 3)

def atBand (i p q r : ℕ) (e : Expr) :=
  (changeAt i (N p + N q * .var i) (N r * (N 1 + .var i)) e).top

def testBand (e : Expr) (l u d j k m : ℕ) :=
  atBand 2 j k m (atBand 1 l u d (atBand 0 2 0 1 e))

set_option maxRecDepth 32000

theorem checked0 :
    Radix.check 4 (testBand (test H₀) 0 1 2 0 1 1) = true := by decide +kernel

theorem checked1 :
    Radix.check 4 (testBand (test H₀) 1 2 2 0 1 1) = true := by decide +kernel

theorem checked2 :
    Radix.check 4 (testBand (test H₁) 0 1 2 0 8 11) = true := by decide +kernel

theorem checked3 :
    Radix.check 4 (testBand (test H₁) 1 2 2 0 8 11) = true := by decide +kernel

theorem checked4 :
    Radix.check 4 (testBand (test H₂) 0 1 3 8 11 11) = true := by decide +kernel

theorem checked5 :
    Radix.check 4 (testBand (test H₂) 2 3 6 8 11 11) = true := by decide +kernel

theorem checked6 :
    Radix.check 4 (testBand (test H₂) 1 2 2 8 11 11) = true := by decide +kernel

end Cap
end
end SPR.N9.SplitGain

