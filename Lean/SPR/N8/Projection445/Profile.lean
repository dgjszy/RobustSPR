import SPR.N8.Shared44.Catalogue

/-!
# The two values and projection of the same residual quadratic
-/

namespace SPR.N8.Projection445

noncomputable section

open Scale44 Shared44


/-- Weak readings before selecting the sign of the projection.
The positive semidefinite bound concerns only the lower residual. -/
structure Profile where
  G : Geometry
  Q : Shape G
  A : Q.Readings
  early : Early G
  disc : Q.e ^ 2 ≤ Q.C

namespace Profile

variable (P : Profile)

/-- Reciprocal of the distance from the first weak even root, in
units chosen by the first two weak even roots. -/
def n := 1 / (1 + P.G.j)
def M := 1 / (1 + P.G.l)
def κ := 1 / (1 + P.G.x)
def V := 1 / P.Q.f (-1)
def U := (1 + P.Q.e) * P.V
def σ := P.Q.C * P.V
def ξ := P.U / P.n

theorem np : 0 < P.n := one_div_pos.mpr (add_pos zero_lt_one P.G.jp)
theorem Mp : 0 < P.M := one_div_pos.mpr (add_pos zero_lt_one P.G.lp)
theorem κp : 0 < P.κ := one_div_pos.mpr (add_pos zero_lt_one P.G.xp)
theorem Vp : 0 < P.V := one_div_pos.mpr (P.Q.positive P.A)
theorem σp : 0 < P.σ := mul_pos P.Q.cp P.Vp

theorem Jn : P.G.J < P.n :=
  one_div_lt_one_div_of_lt (add_pos zero_lt_one P.G.jp)
    (add_lt_add_right (Shape.jp P.G) _)
theorem nM : P.n < P.M :=
  one_div_lt_one_div_of_lt (add_pos zero_lt_one P.G.lp)
    (add_lt_add_right P.G.lj _)
theorem M1 : P.M < 1 :=
  (div_lt_one (add_pos zero_lt_one P.G.lp)).mpr (lt_add_of_pos_right _ P.G.lp)
theorem κJ : P.κ < P.G.J :=
  one_div_lt_one_div_of_lt (add_pos zero_lt_one P.G.yp)
    (add_lt_add_right P.G.yx _)
theorem tκ : P.G.t < P.κ :=
  one_div_lt_one_div_of_lt (add_pos zero_lt_one P.G.xp)
    (add_lt_add_right P.G.xd _)

theorem unit : P.Q.f (-1) * P.V = 1 := mul_one_div_cancel (P.Q.positive P.A).ne'

theorem variance : P.U ^ 2 ≤ P.V := by
  have he : (1 + P.Q.e) ^ 2 ≤ P.Q.f (-1) := by
    unfold Shape.f
    linarith only [P.disc]
  rw [U, mul_pow]
  calc
    _ ≤ P.Q.f (-1) * P.V ^ 2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = P.V := by rw [sq, ← mul_assoc, P.unit, one_mul]

theorem identity : P.σ = 1 - 2 * P.U + P.V := by
  have h := P.unit
  unfold Shape.f at h
  unfold σ U
  linarith only [h]

theorem square (t : ℝ) :
    P.Q.f (-t) * P.V =
      (t + (1 - t) * P.U) ^ 2 + (1 - t) ^ 2 * (P.V - P.U ^ 2) := by
  have h := P.identity
  unfold σ U at h
  unfold Shape.f U
  linear_combination t ^ 2 * h

end Profile

end
end SPR.N8.Projection445
