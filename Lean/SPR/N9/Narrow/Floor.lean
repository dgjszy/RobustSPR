import SPR.N9.Narrow.Collect

/-!
# A single lower price for both sectors
-/

namespace SPR.N9.Billing

noncomputable section

open Narrow

namespace Site

variable (S : Site)


def ce₀ := (S.e - S.γ S.f₀ * (S.e * S.scale ^ 3 / S.pad)) / S.B
def cash (s k j : ℕ) (X : ℝ) :=
  S.f₀ + S.ce₀ + S.due s + k * (S.V * (1 - S.δ * S.q₀)) + j * S.parabola X
def mass (s j g : ℕ) (X : ℝ) :=
  S.δ ^ 2 * S.z ^ (g + 1) * S.slack j X / (S.pad * S.u₀ s)
def slope (s k j : ℕ) (X : ℝ) :=
  2 / S.δ + S.e / S.scale + (k * S.V + j * X) / S.z + s * S.p / S.u₀ s

def floorPrice (s k j g : ℕ) (X : ℝ) : Triple :=
  ⟨S.cash s k j X,S.mass s j g X,S.slope s k j X⟩

theorem ce₀_le : S.ce₀ ≤ S.ce S.f₀ :=
  div_le_div_of_nonneg_right (sub_le_sub_left
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ S.pad_pos).mpr S.upper_eb)
      (S.γp S.f₀V).le) _) S.Bp.le

theorem cash_le (s k j : ℕ) (P : Triple) (X : ℝ) (hc : j * S.parabola X ≤ P.fee) :
    S.cash s k j X ≤ (S.layer s k * P).fee := by
  simp only [cash,Triple.fee_prod,layer,S.cost_V S.price_gamma]
  linarith only [hc,S.ce₀_le]

theorem slack_pos (j : ℕ) {X : ℝ} (hx : S.inRange X) : 0 < S.slack j X :=
  add_pos_of_pos_of_nonneg S.zp (mul_nonneg S.Bp.le
    (mul_nonneg (by positivity) (sub_nonneg.mpr hx.2)))

theorem mass_pos (s j g : ℕ) {X : ℝ} (hx : S.inRange X) : 0 < S.mass s j g X :=
  div_pos (mul_pos (mul_pos (pow_pos S.δp _) (pow_pos S.zp _)) (S.slack_pos j hx))
    (mul_pos S.pad_pos (S.u₀p s))

theorem front_floor : S.δ ^ 2 / S.pad ≤ S.front := by
  rw [front,← mul_one_div (S.δ ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_le_div_iff₀ S.pad_pos S.Ebp,one_mul]
  exact S.width_ratio

theorem slope_pos (s k j : ℕ) {X : ℝ} (hx : S.inRange X) : 0 < S.slope s k j X := by
  have h₁ := S.δp
  have h₂ := S.scale_pos
  have h₃ := S.zp
  have h₄ := S.u₀p s
  have h₅ := S.pp
  have h₆ := S.en
  have h₇ := S.Vp
  have h₈ := hx.1
  rw [slope]
  positivity

theorem slope_le (s k j : ℕ) (P : Triple) (X : ℝ) (hr : P.rate = j * X / S.z) :
    S.slope s k j X ≤ (S.layer s k * P).rate := by
  simp only [slope,Triple.rate_prod,layer,hr,add_div]
  rw [show hat S.B S.V = S.V / S.z from rfl,mul_div_assoc (k : ℝ) S.V S.z]
  linarith only [S.low_eb]

end Site

end
end SPR.N9.Billing

