import Mathlib.Tactic

/-!
# Distances from the common true root, with one independent auxiliary endpoint
-/
namespace SPR.N9.Plane
noncomputable section

/-- All distances are positive. In particular r is the actual fourth distance,
and t the other endpoint of the shortened interval. -/
structure Data where
  h : ℝ
  b : ℝ
  t : ℝ
  a : ℝ
  r : ℝ
  z : ℝ
  p : ℝ
  u : ℝ
  c : ℝ
  v : ℝ
  q : ℝ
  μ : ℝ
  k : ℝ
  rp : 0 < r
  ra : r < a
  ab : a < b
  at' : a < t
  bh : b < h
  th : t < h
  h1 : h < 1
  bt : b ≠ t
  zp : 0 < z
  zp' : z < p
  pu : p < u
  uc : u < c
  cv : c < v
  vq : v < q
  mp : 0 < μ
  m1 : μ < 1
  kp : 0 < k
  k1 : k < 1

namespace Data
variable (P : Data)
theorem ap : 0 < P.a := P.rp.trans P.ra
theorem bp : 0 < P.b := P.ap.trans P.ab
theorem tp : 0 < P.t := P.ap.trans P.at'
theorem hp : 0 < P.h := P.bp.trans P.bh
theorem b1 : P.b < 1 := P.bh.trans P.h1
theorem t1 : P.t < 1 := P.th.trans P.h1
theorem a1 : P.a < 1 := P.ab.trans P.b1
theorem r1 : P.r < 1 := P.ra.trans P.a1
theorem pp : 0 < P.p := P.zp.trans P.zp'
theorem up : 0 < P.u := P.pp.trans P.pu
theorem cp : 0 < P.c := P.up.trans P.uc
theorem vp : 0 < P.v := P.cp.trans P.cv
theorem qp : 0 < P.q := P.vp.trans P.vq
theorem pc : P.p < P.c := P.pu.trans P.uc
theorem pv : P.p < P.v := P.pc.trans P.cv
theorem pq : P.p < P.q := P.pv.trans P.vq
theorem uq : P.u < P.q := P.uc.trans (P.cv.trans P.vq)
theorem cq : P.c < P.q := P.cv.trans P.vq
theorem zu : P.z < P.u := P.zp'.trans P.pu
theorem zc : P.z < P.c := P.zu.trans P.uc
theorem zv : P.z < P.v := P.zc.trans P.cv
def lam := (P.q - P.p) / (1 + P.q)
def G := (1 + P.p + P.lam) / (1 + P.q)
def Y := P.k * P.a / (P.b * P.h)
def n := 1 / (P.q + P.b) + (P.v - P.p) / ((P.p + P.b) * (P.v + P.h))
def M (y : ℝ) := (1 + y) * (y + P.k * P.a) / (y + P.h) ^ 2
def pi (y : ℝ) := y * (y + P.b) * (y + P.h)
def base (x : ℝ) := (1 - P.μ * x) / (1 - P.k * P.μ * x) * (1 - P.a / x)
def first (x : ℝ) := P.base x * ((P.c + x) / (P.z + x))
def last (x : ℝ) :=
  P.base x * ((1 - x) ^ 4 / ((P.z + x) * (P.h - x))) * (1 - P.a / x)
def falls (f : ℝ → ℝ) := (P.t - P.b) * (f P.t - f P.b) < 0

theorem lp : 0 < P.lam := div_pos (sub_pos.mpr P.pq) (add_pos one_pos P.qp)
theorem Gp : 0 < P.G := div_pos (add_pos (add_pos one_pos P.pp) P.lp) (add_pos one_pos P.qp)
theorem Yp : 0 < P.Y := div_pos (mul_pos P.kp P.ap) (mul_pos P.bp P.hp)
theorem np : 0 < P.n := add_pos (one_div_pos.mpr (add_pos P.qp P.bp))
  (div_pos (sub_pos.mpr P.pv) (mul_pos (add_pos P.pp P.bp) (add_pos P.vp P.hp)))
theorem Mp {y : ℝ} (h : 0 < y) : 0 < P.M y :=
  div_pos (mul_pos (add_pos one_pos h) (add_pos h (mul_pos P.kp P.ap))) (pow_pos (add_pos h P.hp) 2)
theorem pip {y : ℝ} (h : 0 < y) : 0 < P.pi y :=
  mul_pos (mul_pos h (add_pos h P.bp)) (add_pos h P.hp)
end Data

end
end SPR.N9.Plane
