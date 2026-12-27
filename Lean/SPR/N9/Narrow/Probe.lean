import SPR.N9.Billing.Less

/-!
# One lower test valid throughout the narrow case
-/

namespace SPR.N9.Billing

noncomputable section

open SplitGain PolePair Normal

namespace Site

variable (S : Site)


def modulus := 2 + S.p * S.δ
def q₀ := 2 * (S.p - S.n) / S.modulus
def f₀ := S.V - S.z * S.q₀
def ratio := S.p / S.V
def β := 2 * S.ratio / 3
def tax := (1 - S.β) * S.A₀

theorem Ap : 0 < S.A₀ := by rw [A₀]; linarith only [S.less,S.n_p,S.en]
theorem A_cap : S.A₀ < 5 / 2 := by rw [A₀]; linarith only [S.V1,S.e4,S.n2]
theorem ratio_pos : 0 < S.ratio := div_pos S.pp S.Vp
theorem ratio_one : S.ratio < 1 := (div_lt_one S.Vp).mpr S.less
theorem βp : 0 < S.β := by rw [β]; linarith only [S.ratio_pos]
theorem β1 : S.β < 1 := by rw [β]; linarith only [S.ratio_one]
theorem tax_pos : 0 < S.tax := mul_pos (sub_pos.mpr S.β1) S.Ap
theorem tax_cap : S.tax < 5 / 2 :=
  (mul_lt_of_lt_one_left S.Ap (sub_lt_self _ S.βp)).trans S.A_cap
theorem mod_pos : 0 < S.modulus := add_pos (by norm_num) (mul_pos S.pp S.δp)
theorem q₀p : 0 < S.q₀ := div_pos (mul_pos (by norm_num) (sub_pos.mpr S.n_p)) S.mod_pos

theorem q₀bound : S.r ≤ S.z * S.q₀ := by
  rcases S.rn.eq_or_lt with h|h
  · exact h.symm.le.trans (mul_pos S.zp S.q₀p).le
  rw [q₀,← mul_div_assoc,le_div_iff₀ S.mod_pos,modulus]
  linarith only [S.first_loss h,mul_lt_mul_of_pos_left (S.last_simple h) S.pp]

theorem f₀F : S.f₀ ≤ S.F :=
  (sub_le_sub_left S.q₀bound S.V).trans S.small

theorem f₀V : S.f₀ ≤ S.V := sub_le_self _ (mul_pos S.zp S.q₀p).le

theorem price_gamma : S.γ S.f₀ = S.z * (S.δ + S.B * (S.δ * S.q₀)) := by
  rw [γ,f₀,z]
  ring

theorem gamma_floor : S.δ * S.z ≤ S.γ S.f₀ :=
  mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left S.f₀V S.Bp.le) _) S.δp.le

theorem t₀p : 0 < S.t₀ := S.tp.trans S.t_lt

end Site

end
end SPR.N9.Billing

