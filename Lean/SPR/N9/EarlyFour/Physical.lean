import SPR.N9.EarlyFour.Interpolate

/-!
# Actual early quartic, on the original or reciprocal chart

The two observed cash rates include the true first odd root at
the translated origin. Both occur in a single Hermite identity.
-/
namespace SPR.N9.Twelve.Frame
noncomputable section
open EarlyFour
variable (D : Frame)

def earlyFour (z : ℝ) := value D.r D.s D.ρ D.π z

theorem early_value {t : ℝ} (ht : 0 < t) (hc : t < D.c) (he : t ≠ D.η) :
    D.earlyFour t = -cover D.c D.η t * (D.short t * ((t - D.ρ) / (t - D.η))) := by
  have h₁ := sub_pos.mpr hc
  have h₂ := sub_ne_zero.mpr he
  unfold earlyFour value cover short
  field_simp
  ring

theorem early_jet {t A : ℝ} (ht : 0 < t) (hr : D.r < t) (hc : t < D.c)
    (hp : t ≠ D.ρ) (he : t ≠ D.η)
    (ha : D.earlyFour t = -cover D.c D.η t * A) :
    (D.b - D.a) * slope D.r D.s D.ρ D.π t =
      (cover D.c D.η t * D.axisRate t - (D.b - D.a) * jet D.c D.η t) * A := by
  have h₁ := sub_ne_zero.mpr hr.ne'
  have h₂ := sub_ne_zero.mpr (hc.trans D.cs).ne
  have h₃ := sub_ne_zero.mpr hp
  have h₄ := sub_ne_zero.mpr (hc.trans D.cπ).ne
  have h₅ := sub_ne_zero.mpr hc.ne
  have h₆ := sub_ne_zero.mpr he
  let R := 1 / (D.r - t) + 1 / (D.s - t) + 1 / (D.ρ - t) + 1 / (D.π - t)
  let T := 1 / (0 - t) + 1 / (D.c - t) + 1 / (D.η - t)
  have hj : slope D.r D.s D.ρ D.π t = -(D.earlyFour t * R) := by
    unfold EarlyFour.slope earlyFour value R
    simp only [← neg_sub t,div_neg]
    field_simp
    ring
  have hk : jet D.c D.η t = -(cover D.c D.η t * T) := by
    unfold jet cover T
    simp only [← neg_sub t,div_neg,sub_zero]
    field_simp
    ring
  have hl : D.axisRate t = (D.b - D.a) * (R - T) := by
    unfold axisRate earlyRate R T
    ring
  rw [hj,ha,hk,hl]
  ring

theorem early_balance (z : ℝ) :
    (D.b - D.a)^3 * ((D.a - z)^2 * (D.b - z)^2 - D.earlyFour z) =
      budget D.a D.b D.c D.η z D.entryA D.entry (D.axisRate D.a) (D.axisRate D.b) := by
  have hb := D.athe.trans D.ab'
  have hc := D.ab'.trans D.bc
  have he := (D.aρ.trans D.ρη).ne
  have h₁ := D.early_value D.athe hc he
  have h₂ := D.early_value hb D.bc D.ηb.ne'
  exact EarlyFour.balance h₁ h₂ (D.early_jet D.athe D.ra hc D.aρ.ne he h₁)
    (D.early_jet hb (D.ra.trans D.ab') D.bc (D.ρη.trans D.ηb).ne' D.ηb.ne' h₂) z

end
end SPR.N9.Twelve.Frame
