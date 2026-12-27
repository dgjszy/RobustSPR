import SPR.N8.Bounds445.MassBounds

/-!
# Analytic lower bound for the projection at the first contact
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

open Window445

def charge (P : Profile) :=
  (1 - P.G.w + ε * P.r) * P.G.a * (1 - P.κ) ^ 2 / ((1 + P.χ) * (P.G.a + P.G.z * P.κ) ^ 2)

def reserve (P : Profile) := (1 - P.M) * (1 - P.n)

def firstValue (P : Profile) :=
  (P.G.a + P.G.z * P.up) ^ 2 + P.G.z ^ 2 * (P.V - P.up ^ 2)

theorem reserveP (P : Profile) : 0 < reserve P :=
  mul_pos (sub_pos.mpr P.M1) (sub_pos.mpr (P.nM.trans P.M1))

theorem denP (P : Profile) : 0 < (1 + P.χ) * (P.G.a + P.G.z * P.κ) ^ 2 :=
  mul_pos (add_pos zero_lt_one P.χp) (sq_pos_of_pos
    (add_pos P.G.ap (mul_pos P.G.zp P.κp)))

theorem chargeP (P : Profile) : 0 ≤ charge P :=
  div_nonneg (mul_nonneg (mul_pos (add_pos (sub_pos.mpr P.G.w1)
    (mul_pos εp P.rpos)) P.G.ap).le (sq_nonneg _)) (denP P).le

theorem costA (V : Conditions P) : P.σ * charge P ≤
    P.Q.f (-P.G.a) * P.V * reserve P := by
  rw [charge, ← mul_div_assoc, div_le_iff₀ (denP _), reserve]
  linarith only [V.price]

theorem upperA (P : Profile) : P.Q.f (-P.G.a) * P.V ≤ firstValue P := by
  rw [P.square, show 1 - P.G.a = P.G.z by linarith only [P.G.az], firstValue]
  linarith only [mul_le_mul_of_nonneg_left (show P.U ≤ P.up from le_max_left _ _)
    (mul_pos P.G.ap P.G.zp).le]

theorem expandA (P : Profile) :
    P.Q.f (-P.G.a) * P.V = 1 - 2 * P.G.z * (1 - P.U) + P.G.z ^ 2 * P.σ := by
  rw [P.square, P.identity, Geometry.a]
  ring

/-- Either the square root is below z, or its excess square can be
multiplied by the lower bound (1 - up)² for σ. -/
theorem projectA (V : Conditions P) {c : ℝ} (hc : c ^ 2 ≤ charge P / reserve P) :
    (P.G.z + c) * (1 - P.up) ≤ 1 := by
  rcases le_total c P.G.z with h|h
  · apply le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl h)
      (sub_nonneg.mpr P.u1))
    exact mul_le_one₀ (by linarith only [zhalf P]) (sub_nonneg.mpr P.u1)
      (sub_le_self _ P.unn)
  have hh := (div_le_iff₀ (reserveP P)).mpr (costA V)
  have hu : P.σ * c ^ 2 ≤ P.Q.f (-P.G.a) * P.V := by
    have he := mul_le_mul_of_nonneg_left hc P.σp.le
    rw [← mul_div_assoc] at he
    exact he.trans hh
  rw [expandA] at hu
  have hs : (c * (1 - P.up)) ^ 2 ≤ (1 - P.G.z * (1 - P.up)) ^ 2 := by
    linarith only [hu, mul_le_mul_of_nonneg_right (σ₁ P)
      (sub_nonneg.mpr (pow_le_pow_left₀ P.G.zp.le h 2)),
      mul_le_mul_of_nonneg_left (show P.U ≤ P.up from le_max_left _ _)
        P.G.zp.le]
  have he := sub_nonneg.mpr (mul_le_one₀ (z1 P.G) (sub_nonneg.mpr P.u1)
    (sub_le_self _ P.unn))
  nlinarith only [hs, he]

end Fits

end
end SPR.N8.Bounds445
