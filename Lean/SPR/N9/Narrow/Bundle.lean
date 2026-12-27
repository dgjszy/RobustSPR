import SPR.N9.Narrow.EndRows

/-!
# A closed set of estimates for products of paired entries
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


/-- Sum of transformed gaps, all supporting lines of the cost, a first-order
product bound, and the exact rate. -/
def bundle (j : ℕ) (P : Triple) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ a ≤ j * S.V ∧
    (∀ u : ℝ, S.z * (2 * u * a - j * u ^ 2) + (1 - S.V - S.δ * S.q₀) * a ≤ P.fee) ∧
    S.z ^ j * (S.z + S.B * (j * S.V - a)) ≤ S.z * P.mul ∧ P.rate = a / S.z

theorem angle_range {y : ℝ} (h : S.inRange y) : S.inRange (S.angle y) := by
  have hp := S.fac_pos h.2
  refine ⟨div_nonneg (sub_nonneg.mpr h.2) hp.le,(div_le_iff₀ hp).mpr ?_⟩
  have he := mul_nonneg h.1 S.zp.le
  rw [z] at he
  rw [fac]
  linarith only [he]

theorem pair_mul {y : ℝ} (h : S.inRange y) :
    (S.pairedAt y).mul = S.z + S.B * (S.V - S.angle y) := by
  have hp := S.fac_pos h.2
  change S.z / S.fac y = _
  rw [angle,show 1 - S.B * y = S.fac y from rfl]
  apply mul_right_cancel₀ hp.ne'
  rw [div_mul_cancel₀ _ hp.ne',add_mul,mul_assoc S.B,
    sub_mul S.V,div_mul_cancel₀ _ hp.ne']
  rw [fac,z]
  ring

theorem pair_rate {y : ℝ} (h : S.inRange y) :
    (S.pairedAt y).rate = S.angle y / S.z := by
  have hp := S.fac_pos h.2
  change S.V / S.z - y / S.fac y = _
  rw [angle,show 1 - S.B * y = S.fac y from rfl,div_sub_div _ _ S.zp.ne' hp.ne',div_div,
    mul_comm S.z (S.fac y)]
  congr 1
  rw [fac,z]
  ring

theorem solo {y : ℝ} (h : S.inRange y) : S.bundle 1 (S.pairedAt y) := by
  have hr := S.angle_range h
  refine ⟨S.angle y,hr.1,by simpa using hr.2,?_,?_,S.pair_rate h⟩
  · intro u
    change _ ≤ S.cost S.f₀ S.V - S.cost S.f₀ y
    rw [Nat.cast_one]
    linarith only [S.cost_lower S.price_gamma h.2,mul_nonneg S.zp.le (sq_nonneg (u - S.angle y))]
  simp [S.pair_mul h]

end Site

end
end SPR.N9.Billing

