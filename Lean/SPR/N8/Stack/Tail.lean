import SPR.N8.Stack.EarlyRates
import SPR.N8.Central.Actual
import SPR.N8.Vertical.Tangent

/-!
# Unscaled observations at the last contacts

G denotes the last lower odd root. The third upper even root γ is
strictly smaller and has its own two peak bounds. The left width D is
the full polynomial, including a factor X for a regular octic. A translated
width may have a positive constant.
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Middle Chord

def chord (A : Central.Layout) (G : ℝ) :=
  let f := Chord.dist A.x A.y
  f 0 * f A.d * f A.j * f G ≤ f A.u * f A.i * f A.h * f A.l * f A.n

def sharp (A : Central.Layout) (S : ℝ[X]) :=
  let f := Chord.dist A.x A.y
  ratio A.x A.y S < f 0 * f A.c * f A.d * f A.j * f A.u * f A.v * f A.N

def third (A : Central.Layout) (t : ℝ) := (A.c-t)*(A.d-t)*(A.j-t)
def four (A : Central.Layout) (t : ℝ) := (A.r-t)*(A.s-t)*(A.h-t)*(A.l-t)
def high (A : Central.Layout) (t : ℝ) := (A.ξ-t)*(A.β-t)*(A.N-t)

def starts (A : Central.Layout) (G : ℝ) :=
  (A.x - A.u) * (A.x - A.v) < (A.N - G) * (G + A.x - A.u - A.v)

def crest (A : Central.Layout) (γ : ℝ) :=
  2 * (A.i - A.u) * (A.x - A.u) + (max 0 (A.i - A.u - (γ - A.x))) ^ 2 < (A.n - A.x) * (A.n - A.i)

def peak (A : Central.Layout) (γ : ℝ) :=
  ∀ t, A.u < t → t < A.i →
    (t - A.u) * (A.i - t) * (A.x - t) * (A.n - t) < (γ - A.x) * (γ - A.u) * (γ - A.i) * (A.n - γ)

/-- Geometric and polynomial data on the same two spectra. -/
structure Tail (A : Central.Data) where
  w : ℝ
  G : ℝ
  γ : ℝ
  hG : A.h < G
  GN : G < A.N
  γG : γ < G
  xγ : A.x < γ
  Nw : A.N < w
  jw : A.j < w
  wl : w < A.l
  jn : A.j < A.n
  main : chord A.toLayout G
  rise : sharp A.toLayout A.S
  shape : crest A.toLayout γ
  bump : peak A.toLayout γ
  D : ℝ[X]
  E : ℝ[X]
  dw : Width D
  ew : Width E
  m : ℝ
  p : ℝ
  mp : 0 < m
  pp : 0 < p
  sw : A.S.eval w + p*four A.toLayout w*E.eval w = 0
  right : ∀ t, 0 < t → 0 ≤ A.S.eval t + p*four A.toLayout t*E.eval t
  sx : A.S.eval A.x = (m*third A.toLayout A.x)*D.eval A.x
  sy : A.S.eval A.y = (m*third A.toLayout A.y)*D.eval A.y
  left : ∀ t, 0 < t → (m*third A.toLayout t)*D.eval t ≤ A.S.eval t
  sj : 0 < A.S.eval A.j
  tilt : ∃ c, 0 < c ∧ A.S.eval A.h = c*oddProduct A.toLayout A.h ∧
    c*oddProduct A.toLayout A.x < A.S.eval A.x

end
end SPR.N8.Stack
