import SPR.N8.Vertical.Windows
import SPR.N8.Vertical.Disk
import SPR.N8.Horizontal.Cross

/-!
# Two readings of the same vertical pair

The early and late quadratics are retained separately until the early window
has ruled out the small late radius.
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Horizontal (Frame quadAt)
open Projection

/-- Exact identities, two normalized radii and the two real windows. -/
structure Data extends Frame where
  C : Residual toFrame
  hm : C.m ≤ C.e
  me : (A+B)/2 ≤ C.m
  light : C.e^2*(1+O^2)<2*O^2
  nh : C.N < h
  product : (A*B*f*h)^2 = I*P*O*a*k^2*r
  contact : s*A*B*f*h = u*v*k^2*C.e*C.N
  first : ∀ z, 0 ≤ z → k*z < 1 →
    weak toFrame 1 z * actual toFrame 1 (1/k) * (1+s*z)^4 <
      C.value 1 z * (1+s*(1/k))^4
  last : ∀ μ, 0 ≤ μ → μ < 1 →
    weak toFrame 1 (-μ) * actual toFrame 1 (-1) * ((1-s*μ)*(1-s*O*μ)^3) <
      toFrame.square 1 (-μ) * ((1-s)*(1-s*O)^3)

def Mapped.data {S Q : ℝ[X]} {P : Sheets S Q} {F : Frame} {C : Residual F} (p : Mapped P C)
    (h : Early P.toLayout Q) (hs : P.q * Vertical.upper P.toLayout P.s < P.D.eval P.s)
    (hh : P.q * Vertical.upper P.toLayout P.h < P.D.eval P.h) : Data :=
  ⟨F,C,(p.upper h).1,(p.upper h).2.2,p.soft h,p.late h,p.product,p.contact,
    p.window₁ hs,p.window₀ hh⟩

end
end SPR.N8.Vertical
