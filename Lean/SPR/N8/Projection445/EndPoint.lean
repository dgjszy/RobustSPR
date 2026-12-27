import SPR.N8.Projection445.Mass

/-!
# The lower quadratic evaluated at the last weak even root
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

open Shared44.Shape

def point := 1 / P.G.l
def realK := 1 / (1 + P.G.K)
def realN := 1 / (1 + P.G.N)
def dist := 1 - P.M
def residual := P.M ^ 2 - 2 * P.M * P.U + P.V
def offset := 1 - (1 - P.G.Δ) * P.M

theorem dist_pos : 0 < P.dist := sub_pos.mpr P.M1

theorem position : P.point * P.dist = P.M := by
  rw [dist, point, M]
  have h := P.G.lp
  field_simp
  ring

theorem eval_end : P.Q.Z P.point = od P.G P.point * low P.G P.point := by
  rw [P.A.base]
  have he : P.G.l * P.point = 1 := mul_one_div_cancel P.G.lp.ne'
  rw [ev, he, sub_self, mul_zero, zero_mul, add_zero]

theorem signed {x : ℝ} (h : 0 < x) :
    (1 - x * P.point) * P.dist = -((1 + x) * (P.M - 1 / (1 + x))) := by
  rw [sub_mul, one_mul, mul_assoc, P.position, dist, mul_sub (1 + x),
    mul_one_div_cancel (add_pos zero_lt_one h).ne']
  ring

theorem at_head : (1 + P.G.Δ * P.point) * P.dist = P.offset := by
  rw [add_mul, one_mul, mul_assoc, P.position, offset, dist]
  ring

theorem at_pair :
    P.Q.f P.point * P.V * P.dist ^ 2 = P.residual := by
  have h := P.square (-P.point)
  rw [neg_neg] at h
  rw [h, residual]
  have hu : (1 - -P.point) * P.dist = 1 := by
    rw [sub_mul, neg_mul, P.position, dist]
    ring
  rw [add_mul, ← mul_pow, mul_right_comm _ (_ - _), ← mul_pow, hu,
    add_mul, mul_right_comm _ P.U, hu, neg_mul, P.position]
  ring

/-- Evaluation removes the pole without a sign assumption on U. -/
theorem left_end :
    P.Q.Z P.point * P.V * P.dist ^ 8 =
    ((1 + P.G.x) * (1 + P.G.y)) ^ 2 *
      (((P.M - P.κ) * (P.M - P.G.J)) ^ 2 * P.offset ^ 2 * P.residual) := by
  rw [Shape.Z]
  calc
    _ = (((1 - P.G.x * P.point) * P.dist) *
          ((1 - P.G.y * P.point) * P.dist)) ^ 2 *
        ((1 + P.G.Δ * P.point) * P.dist) ^ 2 *
        (P.Q.f P.point * P.V * P.dist ^ 2) := by ring
    _ = _ := by
      rw [P.signed P.G.xp, P.signed P.G.yp, P.at_head, P.at_pair, neg_mul_neg]
      rw [κ, Geometry.J]
      simp only [mul_pow]
      ac_rfl

end Profile

end
end SPR.N8.Projection445
