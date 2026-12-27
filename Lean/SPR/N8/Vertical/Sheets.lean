import SPR.N8.Vertical.Layout

/-!
# Two actual spectra and the full even width in the reversed chart
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Twin

def four (A : Layout) (t : ℝ) := (A.r-t)*(A.c-t)*(A.d-t)*(A.j-t)
def pair (A : Layout) (t : ℝ) := (A.u-t)*(A.v-t)
def line (A : Layout) (t : ℝ) := (A.a-t)*(A.b-t)*(A.w-t)*(A.y-t)
def third (A : Layout) (t : ℝ) := (A.i-t)*(A.s-t)*(A.h-t)
def upper (A : Layout) (t : ℝ) := (A.α-t)*(A.β-t)*(A.g-t)

/-- The two residual quadratics are initially ordered by their intercepts. -/
structure Sheets (S Q : ℝ[X]) extends Layout where
  L : Pair
  M : Pair
  order : L.p ≤ M.p
  E : ℝ[X]
  D : ℝ[X]
  p : ℝ
  m₀ : ℝ
  f : ℝ
  q : ℝ
  pp : 0 < p
  mp : 0 < m₀
  fp : 0 < f
  qp : 0 < q
  top : S.coeff 8 = p*f
  pos : 0 < Q.coeff 8
  ew : Middle.Width E
  dw : Middle.Width D
  dd : D.natDegree ≤ 3
  ez : E.eval 0 = 0
  first : ∀ t, S.eval t = S.coeff 8*(line toLayout t)^2
  second : ∀ t, Q.eval t = Q.coeff 8*L.val t*M.val t*(v-t)^2*(u-t)^2
  gap : ∀ t, S.eval t = Q.eval t+p*four toLayout t*E.eval t
  at_c : S.eval c = c*(m₀*third toLayout c)*(q*upper toLayout c)
  at_d : S.eval d = d*(m₀*third toLayout d)*(q*upper toLayout d)
  lower₀ : ∀ t, 0 < t → t*(m₀*third toLayout t)*D.eval t ≤ S.eval t
  lower₁ : ∀ t, 0 < t → t*(m₀*third toLayout t)*D.eval t ≤ Q.eval t

namespace Sheets

variable {S Q : ℝ[X]} (P : Sheets S Q)

include P in
theorem positive : 0 < S.coeff 8 := P.top.trans_gt (mul_pos P.pp P.fp)

def scale (_P : Sheets S Q) := Real.sqrt (Q.coeff 8/S.coeff 8)

theorem scale_pos : 0 < P.scale := Real.sqrt_pos.mpr (div_pos P.pos P.positive)

theorem same {t : ℝ} (h : four P.toLayout t = 0 ∨ t = 0) : S.eval t = Q.eval t := by
  rw [P.gap]
  rcases h with h|h
  · rw [h,mul_zero,zero_mul,add_zero]
  · rw [h,P.ez,mul_zero,add_zero]

theorem reading {t : ℝ} (h : four P.toLayout t = 0 ∨ t = 0) :
    (line P.toLayout t) ^ 2 = P.scale ^ 2 * P.L.val t * P.M.val t * (pair P.toLayout t) ^ 2 := by
  have he := P.same h
  rw [P.first,P.second] at he
  have hp := P.positive
  rw [scale,Real.sq_sqrt (div_pos P.pos hp).le,pair]
  field_simp
  linear_combination he

end Sheets

end
end SPR.N8.Vertical
