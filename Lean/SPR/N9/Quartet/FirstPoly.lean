import SPR.N9.Cross.Cone

/-!
# Integer inequality forcing payment for the second derivative
-/

namespace SPR.N9.Quartet

noncomputable section

open Lean.Grind.CommRing SPR.N8.Certificate SPR.N6.Tail.ExprValue
open Cross.Cone

namespace Seal


section

variable {R : Type} [Add R] [Sub R] [Mul R] [Pow R ℕ] [NatCast R]

def X₁ (m t d y : R) :=
  N 5 * m ^ 3 + m ^ 2 * (N 20 * t + N 24 * y + N 11) +
    m * (N 55 * t ^ 2 + N 14 * t * y + N 24 * t + N 4 * d * y + N 12 * d + y) +
    N 15 * t ^ 3 + t ^ 2 * (N 14 * y + N 21) +
    t * (N 12 * d * y + N 8 * d + N 3 * y ^ 2 + N 4 * y + N 3) +
    d ^ 2 * (N 22 * y + N 8) + N 18 * d * y ^ 2 + N 3 * y ^ 3 + N 22 * y ^ 2 + N 27 * y

def X₂ (m t d y : R) :=
  N 38 * m ^ 2 + m * (N 2 * d + N 123 * y + N 32) + t * (N 92 * y + N 66) +
    N 7 * d ^ 2 + N 40 * d + N 112 * y ^ 2 + N 39 * y

def C (m p Q t : R) := N 2 * p * (N 1 + Q) * (m + t) + m * (p + m)
def L (p Q B a d : R) := p * Q * B * (a + N 2 * d)

def form₁ (m p G Q a B t d y : R) :=
  let c := C m p Q t
  let l := L p Q B a d
  let F₁ := N 8 * l * G - N 2 * d * c * (N 8 + N 17 * Q)
  let F₂ := l - c * (N 2 * d + (p + t) * Q * y * a)
  let M := t * (p + Q) - m ^ 2 * G * (p + t)
  G * X₁ m t d y * F₁ + N 24 * (N 5 * G ^ 2 * F₂ - Q * d * X₂ m t d y * M)

def major (m t d y : R) :=
  let G := m + N 2 * t + d
  let p := N 1 + m
  let a := G + N 2 * y
  form₁ m p G (G + y) a (p + a) t d y

end

def firstExpr := major (.var 0 : Expr) (.var 1) (.var 2) (.var 3)

theorem first_checked : Radix.check 4 firstExpr = true := by decide +kernel

def arg (m t d y : ℝ) : ℕ → ℝ
  | 0 => m
  | 1 => t
  | 2 => d
  | _ => y

theorem first_positive {m t d y : ℝ} (hm : 0 < m) (ht : 0 < t)
    (hd : 0 < d) (hy : 0 < y) : 0 ≤ major m t d y := by
  apply Radix.sound first_checked (arg m t d y)
  intro i
  match i with
  | 0 => exact hm.le
  | 1 => exact ht.le
  | 2 => exact hd.le
  | i + 3 => exact hy.le

end Seal

end
end SPR.N9.Quartet

