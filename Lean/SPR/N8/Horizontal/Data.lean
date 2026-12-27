import SPR.N8.Horizontal.Separation

/-!
# Fields measured on the two upper-even sheets

The first sheet Q is a square and the second sheet S supplies two
residual pairs. The factor f of the true even end is not fixed.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Twin

def even (A : Layout) (t : ℝ) := (A.r-t)*(A.s-t)*(A.h-t)*(A.l-t)
def upper (A : Layout) (t : ℝ) := (A.α-t)*(A.β-t)*(A.g-t)*(A.δ-t)
def third (A : Layout) (t : ℝ) := (A.c-t)*(A.d-t)*(A.j-t)

def sq (A : Layout) (t : ℝ) := (A.a-t)^2*(A.b-t)^2*(A.w-t)^2*(A.y-t)^2

/-- All six contact rows on the actual spectra in one common orientation. -/
structure Data (S Q : ℝ[X]) extends Layout where
  L : Pair
  M : Pair
  E : ℝ[X]
  D : ℝ[X]
  m : ℝ
  f : ℝ
  p : ℝ
  pp : 0 < p
  fp : 0 < f
  mp : 0 < m
  top : S.coeff 8 = p*f
  also : Q.coeff 8 = S.coeff 8
  early : L.m < a
  late : y < M.m
  gate : Gate toLayout
  ew : Middle.Width E
  dw : Middle.Width D
  dd : D.natDegree ≤ 3
  first : ∀ t, Q.eval t = Q.coeff 8*(a-t)^2*(b-t)^2*(w-t)^2*(y-t)^2
  second : ∀ t, S.eval t = S.coeff 8*L.val t*M.val t*(v-t)^2*(u-t)^2
  gap : ∀ t, S.eval t = Q.eval t+t*(m*third toLayout t)*D.eval t
  nonneg : ∀ t, 0 < t → 0 ≤ S.eval t
  at_c : Q.eval c = S.coeff 8*even toLayout c*upper toLayout c
  at_d : Q.eval d = S.coeff 8*even toLayout d*upper toLayout d
  lower₀ : ∀ t, 0 < t → p*even toLayout t*E.eval t ≤ Q.eval t
  lower₁ : ∀ t, 0 < t → p*even toLayout t*E.eval t ≤ S.eval t

namespace Data

variable {S Q : ℝ[X]} (P : Data S Q)

include P in
theorem positive : 0 < S.coeff 8 := P.top.trans_gt (mul_pos P.pp P.fp)
theorem square (t : ℝ) : Q.eval t = S.coeff 8 * sq P.toLayout t := by
  rw [P.first,P.also,sq]
  ring

theorem value {t : ℝ} (hz : third P.toLayout t = 0) :
    sq P.toLayout t = P.L.val t * P.M.val t * (P.v - t) ^ 2 * (P.u - t) ^ 2 := by
  have h := P.gap t
  rw [P.second,P.square,hz,mul_zero,mul_zero,zero_mul,add_zero] at h
  apply mul_left_cancel₀ P.positive.ne'
  exact h.symm.trans (by ring)

end Data

end
end SPR.N8.Horizontal
