import SPR.N8.Five.Actual

/-!
# The second triple of double roots and the upper cubic
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

open Five

def corner (B : Data) (t : ℝ) := B.q t+B.δ*B.X t*B.E.eval t

/-- No sign assumption is imposed on the coefficient of degree four in E. -/
structure Upper (B : Data) where
  b : ℝ
  ρ : ℝ
  L : Twin.Pair
  cb : B.c < b
  bs : b < B.s
  jm : B.j < B.m
  ed : B.E.natDegree ≤ 4
  hb : B.H.eval b+B.D.eval b < 0
  hm : 0 < B.H.eval B.m+B.D.eval B.m
  hr : corner B B.r = B.γ*B.T B.r*(B.H.eval B.r+B.D.eval B.r)
  factor : ∀ t, corner B t = ρ*((t-b)^2*(t-B.m)^2*(t-B.p)^2*L.val t)

def e (B : Data) := B.δ*B.E.coeff 4
def sigma (B : Data) := B.r+B.s+B.h+B.l

namespace Upper

variable {B : Data} (A : Upper B)

def total := A.b+B.m+B.p
def Λ := 2*A.total-B.s-B.h
def ν := -2*A.ρ*A.L.m
theorem rb : B.r < A.b := B.ra.trans (B.ac.trans A.cb)
theorem bu : A.b < B.u := A.bs.trans B.su

end Upper

theorem en (B : Data) : 0 ≤ e B := mul_nonneg B.dp.le (B.ew.coeff _ )

end
end SPR.N8.Triple
