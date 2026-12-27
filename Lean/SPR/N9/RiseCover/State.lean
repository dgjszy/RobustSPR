import SPR.N9.RiseCover.RealCell

/-!
# Scalar hypotheses to be tested on the three-coordinate cover

All variables are in units of the true lower second even root.
Only p, d and x are bisected. Auxiliary variables remain real.
The interface separates bounds from the two widths and the charge
at the maximizing row. Its realization is a separate proof obligation.
-/

noncomputable section
namespace SPR.N9.RiseCover

/-- Scalar low-root and price bounds. The variables p, d, x are the
second upper even root, first odd displacement and reciprocal of I. -/
structure State where
  p : ℝ
  d : ℝ
  x : ℝ
  domain : Domain p d x
  r : ℝ
  e : ℝ
  c : ℝ
  t : ℝ
  y : ℝ
  g : ℝ
  v : ℝ
  k : ℝ
  rp : 0 < r
  total : p + r < 1
  ep : 0 < e
  eu : e < p
  cp : 0 < c
  cu : c < 2
  tp : 0 < t
  gp : 0 < g
  yp : 1 - p * x < y
  yu : y < 1
  cost : p * (1 + d) < e * c
  root : p * (1 + d) < c * (r + d)
  low : (p - d) * (p + r) * (1 - e) ≤ (p - e) * (p + r + 2 * p * (1 - r))
  slack : t ≤ 1 - (p - d) * (1 + p) / (4 * p)
  pole : c + p - 1 ≤ t * g
  straight : g * y ≤ 1
  square : 4 * g * y ≤ (2 - p - r + y) ^ 2
  base : 1 < v
  early : (1+d) * (1 - (p-d)*x) ≤ v * (e*c)
  kp : 0 ≤ k
  ku : k ≤ 1
  first : k * (v - x) ≤ 1 - x
  second : k * (x * d * (1 - p*x)) ≤ (1 - x) * (1 - x - d*x)

/-- Data at the same selected reciprocal node u. A and B are the
two displaced high factors and m is the joint slope. -/
structure Charge (s : State) where
  u : ℝ
  A : ℝ
  B : ℝ
  m : ℝ
  up : 0 < u
  ux : u < s.x
  ap : 0 < A
  bp : 0 < B
  al : s.c * A ≤ s.c * (1-u) - (1-(s.p-s.d)*u) * ((1-s.x)^2 * (1+s.p))
  bl : B ≤ s.x-u
  joint : s.d + s.e / (1+s.p) * (1-s.p*u) * (1-s.p*s.x) ≤ m
  mu : m*u < 1
  bill : (1 + (1-s.k) * s.x * (1-s.p+2*s.d)/2) * (1-s.p*u)^2 <
    s.e * (s.c * (A+B-m/(1-m*u)*A*B))

namespace State
variable (s : State)

theorem pp : 0 < s.p := s.domain.dp.trans s.domain.small
theorem pi : s.p < 1 := s.domain.high.trans (by norm_num)
theorem xi : s.x < 1 :=
  s.domain.bound.trans ((div_lt_one (by linarith only [s.domain.dp])).mpr
    (by linarith only [s.domain.dp]))
theorem xp : 0 < s.x := s.domain.xp
theorem dp : 0 < s.d := s.domain.dp
theorem ds : s.d < s.p := s.domain.small
theorem ri : s.r < 1 := by linarith only [s.pp,s.total]
theorem ei : s.e < 1 := s.eu.trans s.pi
theorem px : s.p * s.x < 1 := (mul_lt_of_lt_one_right s.pp s.xi).trans s.pi
theorem yp' : 0 < s.y := (sub_pos.mpr s.px).trans s.yp
theorem gap : s.d * s.x < 1 - s.x := by
  have h := (lt_div_iff₀ (add_pos one_pos s.dp)).mp s.domain.bound
  linarith only [h]

end State
end SPR.N9.RiseCover
end
