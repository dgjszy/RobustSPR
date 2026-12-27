import SPR.N9.Billing.Marks

/-!
# The actual second mark stays to the left of the midpoint bound
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def t₀ := (1 + S.B) / 2
def z := 1 - S.B * S.V

theorem zp : 0 < S.z := good S.Bp.le S.B1 S.V1.le
theorem δz : S.δ < S.z := sub_lt_sub_left (mul_lt_of_lt_one_right S.Bp S.V1) _

theorem twice : 2 / S.δ < S.ℓ := by
  have aux {y : ℝ} (hy : 0 < y) (hv : y < S.V) :=
    div_pos hy (good S.Bp.le S.B1 (hv.trans S.V1).le)
  have hv := div_pos S.Vp S.zp
  unfold z at hv
  have hh := hat_mono S.Bp.le S.B1 S.HV S.V1.le
  have hl := hat_mono S.Bp.le S.B1 S.LJ (S.JV.trans S.V1).le
  have hg := S.gb_lower
  rw [cap,hat,hat] at hg
  rw [hat,hat] at hh hl
  rw [← S.ℓ_value,S.second_rate,mul_div_assoc]
  linarith only [hg,hh,hl,hv,S.ebn,aux S.Zp S.ZV,aux S.Np S.NV,aux S.Rp S.RV]

theorem t_lt : S.t < S.t₀ := by
  have he := S.twice
  rw [ℓ,div_lt_div_iff₀ S.δp (sub_pos.mpr S.Bt),δ] at he
  rw [t₀]
  linarith only [he]

theorem δℓ : 2 < S.δ * S.ℓ := by
  rw [mul_comm]
  exact (div_lt_iff₀ S.δp).mp S.twice

end Site

end
end SPR.N9.Billing

