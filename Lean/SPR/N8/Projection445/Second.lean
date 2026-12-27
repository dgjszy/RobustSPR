import SPR.N8.Projection445.Harmonic

/-!
# Actual projection cost of the second early contact
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44

namespace Profile

variable (P : Profile)

open Shared44.Shape

def g (t : ℝ) := P.Q.f (-t) * P.V / P.n

def roof := P.G.δ + P.G.V + P.G.m * P.G.F * P.G.ψ P.Q.σ

theorem g_alt (t : ℝ) :
    P.g t = (1 + P.G.j) * (P.Q.f (-t) * P.V) := by
      rw [g, n, div_eq_mul_inv, one_div, inv_inv, mul_comm]

theorem gp (t : ℝ) : 0 ≤ P.g t := by
  rw [g, P.square]
  exact div_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr P.variance))) P.np.le

theorem second_floor :
    multiplier P.G * (P.g P.G.b * ((1 + P.G.b * P.G.K) * (1 + P.G.b * P.G.N))) ≤
      P.Q.Z (-P.G.b) := by
  let G := P.G
  have hm := P.Q.mass P.A
  have hy := add_pos zero_lt_one G.yp
  have hx := add_pos zero_lt_one G.xp
  have ht := sub_pos.mpr G.D1
  let M := ((1 + G.b * G.x) * (1 + G.b * G.y)) ^ 2 * (1 - G.b * G.Δ) ^ 2
  calc
    _ ≤ multiplier G * (P.g G.b * ((1 + G.K) * (1 + G.N) * G.l₀)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (reserve G) (P.gp G.b))
        (mult_pos G).le
    _ = (G.p * ratio G * (1 + G.d) * (1 + G.j) * (1 + G.K) * (1 + G.N)) *
        (ratioX G * G.l₀ * shift G) ^ 2 * (P.Q.f (-G.b) * P.V) := by
      rw [P.g_alt]
      unfold multiplier
      dsimp only [G]
      ring
    _ = M * (P.Q.f (-1) * P.V) * P.Q.f (-G.b) := by
      change ((1 + G.x) * (1 + G.y)) ^ 2 * _ = G.p * ratio G * _ * _ * _ * _ at hm
      rw [← hm, Shared44.lp]
      unfold M ratioX shift
      change ((1 + G.x) * (1 + G.y)) ^ 2 * ((1 - G.Δ) ^ 2 * P.Q.f (-1)) * _ * _ = _
      field_simp
    _ = _ := by
      rw [P.unit]
      unfold M G Shape.Z
      ring

/-- No upper bound on the residual's slope is needed in this comparison. -/
theorem second :
    P.G.g * P.g P.G.b * correction P.G ^ 2 < P.G.H * P.roof := by
  let G := P.G
  have hl := P.second_floor
  rw [P.Q.even_eq P.A, ev_node, neg_neg] at hl
  have hu := P.Q.upper_E P.A
  apply lt_of_mul_lt_mul_right _ (mul_pos (phi_pos G) (block_pos G)).le
  calc
    _ = W G * G.H * (multiplier G * (P.g G.b * ((1 + G.b * G.K) * (1 + G.b * G.N)))) := by
      rw [phi_block]
      dsimp only [G]
      linear_combination -(P.g P.G.b * ((1 + P.G.b * P.G.K) * (1 + P.G.b * P.G.N))) *
        units P.G
    _ ≤ W G * G.H * (block G * P.A.E (-G.b)) :=
      mul_le_mul_of_nonneg_left hl (mul_pos (Wp G) G.Hp).le
    _ < _ := by
      unfold roof G
      linarith only [mul_lt_mul_of_pos_right hu (mul_pos P.G.Hp (block_pos P.G))]

end Profile

end
end SPR.N8.Projection445
