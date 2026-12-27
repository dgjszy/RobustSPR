import SPR.N8.Chord44.LatePrice

/-!
# Quartic residuals on the chord

The transformation uses t = (a x + b y)/(x+y). Keep all five
coefficients, even when the ordinary residual has lower degree.
-/

namespace SPR.N8.Chord44

open Polynomial

noncomputable section

/-- A binary quartic with coefficients ordered by powers of y. -/
structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Form

def atPoint (U : Form) (x y : ℝ) :=
  U.a * x ^ 4 + U.b * x ^ 3 * y + U.c * x ^ 2 * y ^ 2 + U.d * x * y ^ 3 + U.e * y ^ 4

/-- The five coefficients of a lifted quartic. -/
def lift (J : ℝ[X]) (a b : ℝ) : Form :=
  let c := J.coeff 0
  let d := J.coeff 1
  let e := J.coeff 2
  let f := J.coeff 3
  let g := J.coeff 4
  ⟨J.eval a,
    4 * c + (3 * a + b) * d + (2 * a ^ 2 + 2 * a * b) * e + (a ^ 3 + 3 * a ^ 2 * b) * f + 4 *
      a ^ 3 * b * g,
    6 * c + (3 * a + 3 * b) * d + (a ^ 2 + 4 * a * b + b ^ 2) * e + (3 * a ^ 2 * b + 3 * a *
      b ^ 2) * f + 6 * a ^ 2 * b ^ 2 * g,
    4 * c + (a + 3 * b) * d + (2 * b ^ 2 + 2 * a * b) * e + (b ^ 3 + 3 * a * b ^ 2) * f + 4 *
      a * b ^ 3 * g,
    J.eval b⟩

theorem eval4 {J : ℝ[X]} (hd : J.natDegree ≤ 4) (t : ℝ) :
    J.eval t = J.coeff 0 + J.coeff 1 * t + J.coeff 2 * t ^ 2 +
      J.coeff 3 * t ^ 3 + J.coeff 4 * t ^ 4 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  norm_num [Finset.sum_range_succ]

theorem eval_lift {J : ℝ[X]} (hd : J.natDegree ≤ 4) {a b x y t : ℝ}
    (he : (x + y) * t = a * x + b * y) :
    (x + y) ^ 4 * J.eval t = (lift J a b).atPoint x y := by
  calc
    _ = J.coeff 0*(x+y)^4+J.coeff 1*((x+y)*t)*(x+y)^3+
        J.coeff 2*((x+y)*t)^2*(x+y)^2+J.coeff 3*((x+y)*t)^3*(x+y)+
        J.coeff 4*((x+y)*t)^4 := by rw [eval4 hd]; ring
    _ = _ := by
      rw [he]
      dsimp only [atPoint,lift]
      rw [eval4 hd,eval4 hd]
      ring

/-- Scalar normalization at (1,0). -/
def unit (U : Form) : Form := ⟨1,U.b/U.a,U.c/U.a,U.d/U.a,U.e/U.a⟩

theorem unit_eq {U : Form} (h : U.a ≠ 0) (x y : ℝ) :
    U.atPoint x y = U.a * U.unit.atPoint x y := by
  unfold unit atPoint
  dsimp only
  field_simp

end Form

namespace Expanded

variable (P : Expanded)

theorem Sa : 0 < P.S.eval P.a := by
  have h := P.identity P.a
  linarith only [h,P.at_a,mul_neg_of_neg_of_pos P.sign_a P.Ea]

theorem read_P (x y t : ℝ) (he : (x + y) * t = P.a * x + P.b * y) :
    (x + y) ^ 4 * P.P.eval t = P.P.eval P.a *
      ((x + P.B * y) * (x + P.toLayout.S * y) * (x + P.H * y) * (x + P.L * y)) := by
  have hn : P.P ≠ 0 := by intro hz; have := P.sign_a; simp [hz] at this
  have lin (r : ℝ) (h : r < P.a ∨ P.b < r) :
      (x+y)*(r-t) = (r-P.a)*(x+P.dist r*y) := by
    linear_combination -he - y * (P.outside h)
  have h₁ := lin P.r (.inl P.ra)
  have h₂ := lin P.s (.inr P.bs)
  have h₃ := lin P.h (.inr (P.bx.trans P.xh))
  have h₄ := lin P.l (.inr (P.bx.trans (P.xz.trans P.zl)))
  rw [P.quartic.factor hn t,P.quartic.factor hn P.a]
  calc
    _ = P.P.leadingCoeff * ((x+y)*(P.r-t))*((x+y)*(P.s-t)) *
        ((x+y)*(P.h-t))*((x+y)*(P.l-t)) := by ring
    _ = _ := by
      rw [h₁,h₂,h₃,h₄]
      unfold Layout.B Layout.S Layout.H Layout.L
      ring

end Expanded
end
end SPR.N8.Chord44
