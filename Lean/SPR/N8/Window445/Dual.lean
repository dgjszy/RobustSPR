import SPR.N8.Window445.Joint

/-!
# Elimination of the same signed projection at the last contact
-/

namespace SPR.N8.Window445

noncomputable section

open Scale44 Shared44 Projection445

namespace Sample

variable {P : Profile} (S : Sample P)

def debit := S.D₁ / (1-S.Y)

theorem debit_pos : 0 < S.debit := div_pos S.D₁p (sub_pos.mpr S.Y1)

/-- The terminal residual and the window comparison share both U and V. -/
theorem combine (H : S.Valid) :
    S.R * ((1-S.Y)*P.M^2 - P.residual) ≤
      P.M * (1-S.Y) * (P.V*S.lossAt S.debit) := by
  have hy : S.Y*P.M = S.R := div_mul_cancel₀ _ P.Mp.ne'
  have hx := mul_le_mul_of_nonneg_left (S.demand H) P.Mp.le
  have hd : S.debit * (1-S.Y) = S.D₁ := div_mul_cancel₀ _ (sub_pos.mpr S.Y1).ne'
  unfold Projection445.Profile.residual lossAt
  unfold lossAt at hx
  rw [mul_sub P.V,← mul_div_assoc] at hx
  rw [mul_sub P.V,← mul_div_assoc]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos S.up)
  have h := mul_le_mul_of_nonneg_right hx (sq_pos_of_pos S.up).le
  have hu := (sq_pos_of_pos S.up).ne'
  rw [mul_assoc P.M (P.V*1-_), sub_mul (P.V*1),div_mul_cancel₀ _ hu] at h
  rw [mul_assoc (P.M*_) (P.V*1-_), sub_mul (P.V*1),div_mul_cancel₀ _ hu]
  linear_combination h + (P.M*P.V)*hd + (P.V-P.M*S.R)*S.u^2*hy

theorem dual (H : S.Valid) {h : ℝ} (hp : 0 ≤ h) (hh : S.value S.debit ≤ h) :
    (1-S.Y)*P.M^2 ≤ P.lam₀*P.late*(P.M+P.G.U) +
      (1-S.Y)*P.M^2*(S.factor*h) := by
  have hy := sub_pos.mpr S.Y1
  have ht := mul_nonneg S.factorp.le hp
  have h₁ := (S.bill hp hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left P.nM.le S.Rp.le) ht)
  have h₂ := (S.combine H).trans (mul_le_mul_of_nonneg_left h₁ (mul_pos P.Mp hy).le)
  apply le_of_mul_le_mul_left _ S.Rp
  have hr := S.Rp
  linear_combination h₂ + S.R * P.terminal

end Sample

end
end SPR.N8.Window445
