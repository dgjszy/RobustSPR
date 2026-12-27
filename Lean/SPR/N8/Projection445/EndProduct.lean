import SPR.N8.Projection445.EndPoint

/-!
# Factoring the right side at the last root
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

open Shared44.Shape

def inertia := (1 + P.G.d) * (1 + P.G.j) * (1 + P.G.K) * (1 + P.G.N)

def tail := (P.M - P.G.t) * (P.M - P.n) * (P.M - P.realK) * (P.M - P.realN)

def anchor := (1 - P.G.p * P.M) * (1 + P.M / P.G.U) *
  (1 + (1 - P.G.i) / P.G.i * P.M)

theorem plus (x : ℝ) :
    (1 + P.point / x) * P.dist = 1 + (1 / x - 1) * P.M := by
  rw [add_mul, div_mul_eq_mul_div, P.position, one_mul, dist, sub_mul,
    one_mul, div_mul_eq_mul_div 1 _ P.M, one_mul]
  ring

theorem anchor_eq :
    ((1 + P.point / P.G.s) * P.dist) *
      ((1 + P.point / P.G.c) * P.dist) *
      ((1 + P.point / P.G.i) * P.dist) = P.anchor := by
  have h₁ : 1 / P.G.c - 1 = 1 / P.G.U := by
    have hp := P.G.cp
    have hc := sub_pos.mpr P.G.c1
    rw [Geometry.U]
    field_simp
  have h₂ : 1 / P.G.i - 1 = (1 - P.G.i) / P.G.i := by
    have hp := P.G.ip
    field_simp
  rw [P.plus, P.plus, P.plus, h₁, h₂, anchor, Geometry.p, div_mul_eq_mul_div 1 _ P.M, one_mul]
  ring

theorem right_end :
    od P.G P.point * low P.G P.point * P.V * P.dist ^ 8 =
      P.anchor * P.tail * P.dist * (P.inertia * P.V) := by
  rw [od, low]
  calc
    _ = (((1 + P.point / P.G.s) * P.dist) * ((1 + P.point / P.G.c) * P.dist) *
          ((1 + P.point / P.G.i) * P.dist)) *
        (((1 - P.G.d * P.point) * P.dist) * ((1 - P.G.j * P.point) * P.dist) *
          ((1 - P.G.K * P.point) * P.dist) * ((1 - P.G.N * P.point) * P.dist)) *
        P.dist * P.V := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    _ = _ := by
      rw [P.anchor_eq, P.signed P.G.dp, P.signed P.G.jp, P.signed P.G.Kp, P.signed P.G.Np]
      simp only [mul_neg, neg_mul, neg_neg]
      unfold tail inertia Geometry.t realK realN n
      ac_rfl

theorem rescale :
    P.inertia * P.V =
    ((1 + P.G.x) * (1 + P.G.y)) ^ 2 *
      (P.lam₀ / P.G.s * P.scale ^ 2 * P.G.i * P.G.U) := by
  have hh := P.mass
  unfold Geometry.k Geometry.t Geometry.J n at hh
  unfold inertia
  have hd := P.G.dp
  have hy := P.G.yp
  have hj := P.G.jp
  have hs := P.G.sp
  field_simp at hh ⊢
  linarith only [hh]

theorem balanced :
    ((P.M - P.κ) * (P.M - P.G.J)) ^ 2 * P.offset ^ 2 * P.residual =
      P.anchor * P.tail * P.dist * (P.lam₀ / P.G.s * P.scale ^ 2 * P.G.i * P.G.U) := by
  have hx := P.left_end
  rw [P.eval_end, P.right_end, P.rescale, mul_left_comm] at hx
  exact (mul_left_cancel₀ (sq_pos_of_pos (mul_pos (add_pos zero_lt_one P.G.xp)
    (add_pos zero_lt_one P.G.yp))).ne' hx).symm

end Profile

end
end SPR.N8.Projection445
