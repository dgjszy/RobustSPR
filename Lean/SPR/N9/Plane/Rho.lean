import SPR.N9.Plane.Tests

/-!
# The unique auxiliary scale from the common central price
-/
namespace SPR.N9.Plane
noncomputable section

namespace Data
variable (P : Data)

def ρ := Real.sqrt (P.k * P.a / (P.b * P.t))
def U₀ := 1 - P.h + (1 - P.b) * (1 - P.t) * P.ρ ^ 2 / (1 - P.ρ ^ 2)

theorem rhop : 0 < P.ρ := Real.sqrt_pos.2
  (div_pos (mul_pos P.kp P.ap) (mul_pos P.bp P.tp))
theorem rho_sq : P.ρ ^ 2 = P.k * P.a / (P.b * P.t) :=
  Real.sq_sqrt (div_pos (mul_pos P.kp P.ap) (mul_pos P.bp P.tp)).le
theorem relation : P.b * P.t * P.ρ ^ 2 = P.k * P.a := by
  rw [P.rho_sq,mul_div_cancel₀ _ (mul_pos P.bp P.tp).ne']
theorem gain_eq : P.Y = P.t * P.ρ ^ 2 / P.h := by
  rw [Y,← P.relation]
  have h := P.bp
  field_simp
theorem gain_product : P.b * P.h * P.Y = P.k * P.a :=
  mul_div_cancel₀ _ (mul_pos P.bp P.hp).ne'

namespace Tests
variable {P} (h : P.Tests)
include h
theorem a_lt : P.a < P.b * P.t := by
  have hp := mul_pos P.np (mul_pos (sub_pos.mpr P.b1) (sub_pos.mpr P.t1))
  apply lt_of_mul_lt_mul_right _ h.pos.le
  linarith only [mul_pos P.ap hp,h.central]
theorem rho_k : P.ρ ^ 2 < P.k := by
  apply lt_of_mul_lt_mul_left _ (mul_pos P.bp P.tp).le
  linarith only [P.relation,mul_lt_mul_of_pos_right h.a_lt P.kp]
theorem rho1 : P.ρ < 1 := by
  nlinarith only [h.rho_k.trans P.k1,sq_nonneg (P.ρ - 1)]
theorem Yk : P.Y < P.k := by
  rw [Y,div_lt_iff₀ (mul_pos P.bp P.hp)]
  exact mul_lt_mul_of_pos_left h.small P.kp
theorem Y1 : P.Y < 1 := h.Yk.trans P.k1

theorem budget : P.n * P.U₀ < 1 := by
  have hp := add_pos h.pos
    (mul_pos (mul_pos P.np (sub_pos.mpr P.b1)) (sub_pos.mpr P.t1))
  have h₁ := (mul_lt_of_lt_one_left P.ap P.k1)
  have ht := (mul_lt_mul_of_pos_right h₁ hp).trans h.central
  rw [← P.relation,mul_assoc (P.b * P.t)] at ht
  have hh := lt_of_mul_lt_mul_left ht (mul_pos P.bp P.tp).le
  have hu := sub_pos.mpr (h.rho_k.trans P.k1)
  rw [U₀]
  field_simp
  linarith only [hh]
end Tests

end Data

end
end SPR.N9.Plane
