import SPR.N9.Twelve.Edge

/-!
# Normalized reading shared by both pairs of remaining one-ended charts
-/
namespace SPR.N9.Twelve
noncomputable section

open Polynomial SPR.N8 SPR.General.RadiusBound

structure Frame where
  τ : ℝ
  a : ℝ
  b : ℝ
  x : ℝ
  m : ℝ
  z : ℝ
  r : ℝ
  s : ℝ
  h : ℝ
  l : ℝ
  c : ℝ
  d : ℝ
  j : ℝ
  α : ℝ
  i : ℝ
  k : ℝ
  n : ℝ
  ρ : ℝ
  π : ℝ
  γ : ℝ
  δ : ℝ
  η : ℝ
  β : ℝ
  ν : ℝ
  g : ℝ
  p : ℝ
  L : Twin.Pair
  gp : 0 < g
  pp : 0 < p
  αp : 0 < α
  ατ : α < τ
  τr : τ < r
  ra : r < a
  aρ : a < ρ
  ρη : ρ < η
  ηb : η < b
  bc : b < c
  cπ : c < π
  πi : π < i
  id' : i < d
  dx : d < x
  xβ : x < β
  βk : β < k
  kγ : k < γ
  γν : γ < ν
  νδ : ν < δ
  δn : δ < n
  cs : c < s
  sd : s < d
  βh : β < h
  hν : h < ν
  hm : h < m
  mj : m < j
  jδ : j < δ
  δl : δ < l
  kz : k < z
  zm : z < m

namespace Frame
variable (D : Frame)

def weak (t : ℝ) := (t-D.r)*(t-D.s)*(t-D.h)*(t-D.l)
def odd (t : ℝ) := t*(t-D.c)*(t-D.d)*(t-D.j)*(t-D.η)*(t-D.β)*(t-D.ν)
def low (t : ℝ) := (t-D.α)*(t-D.i)*(t-D.k)*(t-D.n)
def high (t : ℝ) := (t-D.ρ)*(t-D.π)*(t-D.γ)*(t-D.δ)
def P (t : ℝ) := D.L.val t*(t-D.a)^2*(t-D.b)^2*(t-D.m)^2
def S (t : ℝ) := D.weak t * D.low t + D.g*D.odd t

/-- The contact before m is either another lower contact or the true odd root. -/
structure Live : Prop where
  upper : ∀ t, D.P t = D.weak t * D.high t + D.p*D.odd t
  first : D.S D.τ = 0
  middle : D.S D.x = 0
  choice : (D.z < D.h ∧ D.S D.z = 0) ∨ D.z = D.ν

def comparison (t : ℝ) := D.low t * D.P t + D.g*D.odd t * D.high t

end Frame

end
end SPR.N9.Twelve
