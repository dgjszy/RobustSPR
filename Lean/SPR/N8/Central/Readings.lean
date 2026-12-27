import SPR.N8.Middle.Exclusion
import SPR.N8.Central.Layout

/-!
# Unnormalized readings for the middle pairs

Both the even and odd products are recorded at the same scale as the
spectrum. The third and fourth true roots on the late chord are retained.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Chord

def EarlyBound (A : Layout) (S : ℝ[X]) :=
  let f := Chord.dist A.a A.b
  A.b / A.a * (f A.u * f A.v * f A.N) ≤ ratio A.a A.b S

def LateBound (A : Layout) (S : ℝ[X]) :=
  let f := Chord.dist A.x A.y
  ratio A.x A.y S < f A.r * f A.s * f A.ξ * f A.v ^ 2 * f A.l * f A.N * f A.n

def evenProduct (A : Layout) (t : ℝ) :=
  (A.r - t) * (A.s - t) * (A.h - t) * (A.l - t) * ((A.α - t) * (A.i - t) * (A.k - t) * (A.n - t))

def oddProduct (A : Layout) (t : ℝ) :=
  t * ((A.c - t) * (A.d - t) * (A.j - t)) * ((A.ξ - t) * (A.β - t) * (A.N - t))

/-- The input consists of the same two sheets and their six true contacts. -/
structure Data extends Layout where
  S : ℝ[X]
  p₄ : ℝ[X]
  P : ℝ[X]
  width : ℝ[X]
  pos : 0 < p₄.coeff 4
  fact : Head.Split S p₄ u v
  early : EarlyBound toLayout S
  late : LateBound toLayout S
  four : Middle.Four P r s h l
  good : Middle.Width width
  weak : ∀ t, 0 < t → 0 ≤ S.eval t + P.eval t * width.eval t
  pa : P.eval a < 0
  pb : P.eval b < 0
  za : S.eval a + P.eval a * width.eval a = 0
  zb : S.eval b + P.eval b * width.eval b = 0
  px : 0 < S.eval x
  zero : S.eval 0 ≥ p₄.coeff 4 * evenProduct toLayout 0
  center : S.eval d ≥ p₄.coeff 4 * evenProduct toLayout d
  /-- For an extra last odd root the ratio of amplitudes is bounded by that of
  the last even distances. With an odd cubic the amplitudes are equal. -/
  odd : ∃ m m', S.eval toLayout.e = m * oddProduct toLayout toLayout.e ∧
    S.eval s = m' * oddProduct toLayout s ∧
    (m = m' ∨ m * (n - s) ≤ m' * (n - toLayout.e))

namespace Data

variable (A : Data)

theorem res_pos {t : ℝ} (ht : 0 < A.S.eval t) : 0 < A.p₄.eval t := by
  rw [A.fact.factor] at ht
  exact pos_of_mul_pos_left (pos_of_mul_pos_left ht (sq_nonneg _)) (sq_nonneg _)

theorem sa : 0 < A.S.eval A.a := by
  linarith only [A.za,mul_neg_of_neg_of_pos A.pa (A.good.pos _ A.ap)]

theorem sb : 0 < A.S.eval A.b := by
  linarith only [A.zb,mul_neg_of_neg_of_pos A.pb (A.good.pos _ A.bp)]

end Data

end
end SPR.N8.Central
