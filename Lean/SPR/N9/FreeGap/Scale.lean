import SPR.N9.FreeGap.Cut

/-!
# The products in the coefficient comparison and the exact common multiplier
-/

noncomputable section
namespace SPR.N9.FreeGap

namespace Map
variable (F : Map)

def scale (R : ℝ) := F.B.n * F.H^2 * (F.B.D + F.B.g) * F.a * R

def W (R v : ℝ) :=
  F.B.n * (F.C + F.m * F.a) * F.N * (F.T * R - F.rate * v)-
    R * (F.C * F.L * F.H * F.T + F.B.n * F.B.E * F.y * F.r * F.mixed)

def P (R : ℝ) := F.B.n * (F.C + F.m * F.a) * F.N * F.axis * F.K * R

def Q (v : ℝ) := F.B.n * F.B.E * F.y * F.K * v

theorem w_eq (R : ℝ) :
    F.W R (F.pay R) =
      F.scale R * (F.B.left F.κ - F.B.rightCost F.κ - F.B.tax) := by
  have hn := F.B.np
  symm
  calc
    _ = F.B.n * F.H^2 * F.a * R * ((F.B.D + F.B.g)*
        (F.B.left F.κ - F.B.rightCost F.κ - F.B.tax)) := by unfold scale; ring
    _ = F.B.n * (F.a * (F.B.E + F.B.L)) * (F.H * (1 - F.B.ν * F.B.g))*
          (R * F.H * (1 - F.B.cut F.κ))-
        R * (F.a * F.B.L * F.H * (F.H * (1 - F.κ * F.B.g)) + F.B.n * (F.H * F.B.j * F.B.g)*
          (F.a * F.H * (F.B.L + F.B.D + F.B.g + F.κ * F.B.L * F.B.D))) := by
        rw [F.B.difference]
        field_simp
        ring
    _ = _ := by
        rw [F.sum,F.mass,F.cut_balance,F.length,F.time,F.joint,W]
        linear_combination -R * F.B.n * F.mixed * F.y_eq

theorem cut_price (R : ℝ) :
    R * F.a * F.H * F.B.cut F.κ = F.b * F.axis * F.pay R := by
  have h := sub_pos.mpr F.a1
  unfold pay
  field_simp
  linear_combination R * F.a * F.cut_eq

theorem pq_eq (R : ℝ) :
    F.P R * F.Q (F.pay R) = F.scale R^2 * (F.B.rightCost F.κ * F.B.tax) := by
  have h : F.C^2 * F.B.j * F.b = F.B.E * F.y := by
    rw [← F.price,F.bz]
    ring
  symm
  rw [F.B.product]
  calc
    _ = F.B.n^2 * (F.H * (F.B.D + F.B.g))^2 * (F.a * (F.B.E + F.B.L))*
        (F.H * (1 - F.B.ν * F.B.g)) * F.B.j * (R * F.a * F.H * F.B.cut F.κ) * R := by
        unfold scale
        ring
    _ = _ := by
        rw [F.distance,F.sum,F.mass,F.cut_price,P,Q]
        linear_combination
          F.B.n^2 * F.K^2 * (F.C + F.m * F.a) * F.N * F.axis * F.pay R * R * h

end Map

end SPR.N9.FreeGap
end
