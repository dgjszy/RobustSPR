import SPR.N9.Quartet.SlopeSign

/-!
# Expand using the actual gain divided by the share
-/

namespace SPR.N9.Quartet

noncomputable section

namespace Model

variable (M : Model)


def ordinary := M.A * (-M.X + M.b + 2 * M.T)

def mixed := M.A * (-M.X + M.a * M.H / 2) + M.b * (M.q - M.g) + M.T * (M.A + M.D)

def total := M.A * (-M.X + M.a * M.H) + M.z + 2 * M.T * M.D

def line := M.g + 5 * M.z - M.z / M.A

def endpoint := M.total - M.b * M.line + 2 * M.b ^ 2

theorem expand :
    Scalar.phi M.m M.p M.k M.q M.a M.g M.T M.r M.J =
      M.ordinary * (1 - M.r) ^ 2 + 2 * M.mixed * M.r * (1 - M.r) + M.endpoint * M.r ^ 2 := by
  have h := M.mp
  have ha := M.Ap
  unfold ordinary mixed endpoint total line
  rw [←M.actual]
  unfold Scalar.phi Scalar.value X z b D Scalar.slope
  change M.A * (M.m / M.p - M.g + (M.m + M.k) / M.p + 2 * M.T + M.a * (M.H * M.r)) -
    (M.m + M.k) / M.p * (2 * (1 + M.q) * M.r + (5 * (M.m / M.p) - 1 - 2 * ((M.m + M.k) / M.p)-
      (M.m / M.p) / M.A) * M.r ^ 2 + 2 * (1 + 2 * M.q - M.k * (1 + M.q) / M.m) * M.r * M.T)+
      M.m / M.p * M.r ^ 2 = _
  rw [M.step]
  field_simp
  unfold A
  rw [M.eq]
  ring

theorem lead_sign : 0 ≤ M.ordinary * (1 - M.r) ^ 2 + 2 * M.mixed * M.r * (1 - M.r) := by
  have hr := sub_pos.mpr M.limit
  have hu := mul_pos M.bp (sub_pos.mpr M.gq)
  have ht := mul_pos M.tp M.Dp
  unfold mixed ordinary
  rcases le_or_gt M.X M.T with h|h
  · have h₀ : 0 ≤ -M.X + M.b + 2 * M.T := by linarith only [h,M.bp,M.tp]
    have h₁ : 0 ≤ -M.X + M.a * M.H / 2 + M.T := by linarith only [h,mul_pos M.ap M.hp]
    have hj : 0 ≤ M.A * (-M.X + M.a * M.H / 2) + M.b * (M.q - M.g) + M.T * (M.A + M.D) := by
      linarith only [hu,ht,mul_nonneg M.Ap.le h₁]
    exact add_nonneg (mul_nonneg (mul_nonneg M.Ap.le h₀) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hj) M.rp.le) hr.le)
  have h₀ : 0 ≤ 2 * M.T - M.X + M.a * M.H * M.r / 2 := by
    rw [mul_assoc M.a,M.actual]
    unfold X
    linarith only [M.funded]
  have h₁ : 0 ≤ 2 * M.T - M.X + M.a * M.H * M.r / 2 + M.r * (M.a * M.H / 2 - M.X) := by
    linarith only [h₀,mul_le_mul_of_nonneg_left (M.twice h) M.rp.le]
  linarith only [mul_nonneg (mul_pos M.Ap hr).le h₁,
    mul_nonneg (mul_pos M.Ap M.bp).le (sq_nonneg (1 - M.r)),
    mul_pos (mul_pos hu M.rp) hr,mul_pos (mul_pos ht M.rp) hr]

theorem contradiction_of_square (h : M.line ^ 2 ≤ 8 * M.total) : False := by
  have hh : 0 ≤ M.endpoint := by
    unfold endpoint
    linarith only [h,sq_nonneg (4 * M.b - M.line)]
  have he := M.negative
  rw [M.expand] at he
  linarith only [he,M.lead_sign,mul_nonneg hh (sq_nonneg M.r)]

end Model
end
end SPR.N9.Quartet

