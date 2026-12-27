import SPR.N9.Opposed.Cap
import SPR.N9.Opposed.Common

/-!
# The two coefficient comparisons to be tested together
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial

namespace Window

variable (h : Window)

def s₁ := 2*(h.A-h.n-h.b-h.W)+h.l

def s₂ (m : Weights) :=
  h.T^2+h.C^2+h.K^2+h.k^2+h.Z^2+m.second h.T -
    (2*(h.A^2+h.n^2+h.b^2+h.W^2)+h.l^2)

def s₃ (m : Weights) :=
  2*(h.A^3-h.n^3-h.b^3-h.W^3)+h.l^3 -
    (h.T^3+h.C^3-h.K^3-h.k^3-h.Z^3+m.third h.T)

def cut := 2*h.A+1/2-(h.b+h.p)/3

def N := h.n+h.W
def x := h.K-2*h.N
def d := 1-h.l

def Cap := (1-h.t)*(1+h.J)*((1+h.n)*(1+h.b)) ≤ 1

end Window

/-- The extra distances seen on the other upper polynomial. -/
structure Ends (h : Window) where
  a : ℝ
  q : ℝ
  r : ℝ
  s : ℝ
  ν : ℝ
  m : ℝ
  H : ℝ
  L : ℝ
  Ar : h.A < r
  rC : r < h.C
  Ca : h.C < a
  aq : a < q
  qs : q < s
  st : s < 1
  νp : 0 < ν
  νT : ν < h.T
  Lp : 0 < L
  LP : L < h.p
  pm : h.p < m
  mH : m < H
  Hb : H < h.b

namespace Ends

variable {h : Window} (e : Ends h)

def M := 2*e.m+2*h.p
def Y := e.H+e.L
def δ := e.M-e.Y
def γ (i : ℕ) := 2*e.a^i+2*e.q^i+e.ν^i-e.r^i-e.s^i
def X₂ := e.H^2+e.L^2-2*e.m^2-2*h.p^2

def k₁ (w : Weights) := e.r+e.s+w.first h.T-e.Y

def k₂ (w : Weights) := e.X₂ - e.γ 2 + w.second h.T

def k₃ (w : Weights) :=
  e.H^3+e.L^3-2*e.m^3-2*h.p^3+e.γ 3-w.third h.T

/-- The equal first derivatives and the lower bound on the second. -/
structure Data (w : Weights) : Prop where
  high : h.Cap
  rate : w.first h.T + e.δ = e.γ 1
  curvature : 0 ≤ e.k₂ w

end Ends

end
end SPR.N9.Opposed

