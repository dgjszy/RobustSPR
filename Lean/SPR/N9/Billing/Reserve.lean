import SPR.N9.Billing.Mean
import SPR.N9.Billing.Surface
import SPR.N9.Billing.Delta

/-!
# Paying the even-width slope without any assumption of nonzero end coefficients
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def ce (f : ℝ) := (S.e - S.δ * (1 - S.B * f) * S.eb) / S.B

theorem cost_of_test {y : ℝ} (h : 0 ≤ Bounds.surface S.j₀ S.B S.n y) :
    (S.e - S.n) * y - S.V / 4 ≤ S.ce 0 := by
  have he : Bounds.surface S.j₀ S.B S.n y * S.n = 16 *
      ((S.e * S.pad - S.δ * S.e * S.scale ^ 3) -
       S.B * ((S.e - S.n) * y - S.δ * S.n ^ 2 / 4) * S.pad) := by
    unfold Bounds.surface
    simp only [Cross.Cone.N,Nat.cast_ofNat,Nat.cast_one]
    rw [S.e_eq,pad,scale,δ]
    ring
  have h₁ := mul_nonneg h S.np.le
  rw [he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left S.upper_eb S.δp.le
  rw [ce,mul_zero,sub_zero,mul_one,le_div_iff₀ S.Bp]
  apply le_of_mul_le_mul_right _ S.pad_pos
  have h₃ := mul_lt_mul_of_pos_right S.delta_bound (mul_pos S.Bp S.pad_pos)
  linarith only [h₁,h₂,h₃]

theorem reserve : max 0 (S.e - S.n) - S.V / 4 ≤ S.ce 0 := by
  obtain ⟨h₁,h₂⟩ := Bounds.both S.jn S.j4 S.Bp S.B1 S.np S.n2
  rw [sub_le_iff_le_add,max_le_iff]
  have hr := S.cost_of_test h₁
  have hs := S.cost_of_test h₂
  constructor <;> linarith only [hr,hs]

theorem even_cost (r : ℝ) :
    max 0 (S.e - S.n) - S.V / 4 - 4 * S.n * S.δ * max 0 (r - S.V) ≤ S.ce (S.V - r) := by
  have h₀ := S.reserve
  rw [ce,mul_zero,sub_zero,mul_one,le_div_iff₀ S.Bp] at h₀
  rw [ce,le_div_iff₀ S.Bp]
  have he := mul_le_mul (le_max_right 0 (r - S.V)) S.eb4 S.ebn (le_max_left _ _)
  linarith only [h₀,mul_le_mul_of_nonneg_left he (mul_pos S.Bp S.δp).le]

end Site

end
end SPR.N9.Billing

