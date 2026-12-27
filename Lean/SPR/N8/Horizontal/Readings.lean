import SPR.N8.Horizontal.Frame

/-!
# The information used from the two horizontal windows

Two readings at the poles are exact. A contact between the poles,
a first derivative bound at the early pole, and two one-sided tests
suffice. No coefficient of order four is used.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


namespace Frame

variable (F : Frame)

def price :=
  F.A * F.B * (1 + F.u * F.k / F.s) * (1 + F.v * F.k / F.s)/
    ((F.u * F.k / F.s) * (F.v * F.k / F.s))

def tangent (N : ℝ) :=
  (F.A * F.B) ^ 2 * (1 / F.B + F.s / (F.u * F.k) + F.s / (F.v * F.k) - F.s / N)

def debit :=
  (F.f + F.h + F.k * (1 + F.u * F.v)) * F.h * F.s ^ 2 / (F.f * F.h) ^ 2

end Frame

/-- Physical consequences, with the true endpoint factors retained. -/
structure Readings extends Frame where
  N : ℝ
  np : 0 < N
  nh : N < h
  product : (A*B*f*h)^2 = I*P*L*R*a*k^2*r
  contact : s*A*B*f*h = u*v*k^2*N
  fee : (1-A)*(1-B)*(1+3*(s/f)) < toFrame.price
  fee' : (1-A)*(1-B)*(1-s/f) < toFrame.price*(1-1/R)
  early : toFrame.tangent N ≤ toFrame.debit
  middle : toFrame.square (k+s) 1 ≤ toFrame.ceiling (k+s) 1 + toFrame.bill (k+s) 1
  first : ∀ z, 0 ≤ z → k*z < 1 →
    toFrame.left z * toFrame.right (1/k) * (1+s*z)^4 <
      toFrame.ceiling 1 z * (1+s*(1/k))^4
  last : ∀ μ, 0 ≤ μ → μ < 1 →
    toFrame.left (-μ) * toFrame.right (-1) * (1-s*O*μ)^4 <
      toFrame.square 1 (-μ) * (1-s*O)^4

end
end SPR.N8.Horizontal
