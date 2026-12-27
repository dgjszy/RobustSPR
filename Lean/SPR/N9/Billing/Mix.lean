import SPR.N9.Billing.Shares
import SPR.N9.Billing.Pool

/-!
# Recombining weights on and off the contact interval
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def total (x : ℝ) := S.m / (1 + x * S.p) + S.high x

theorem unit : (∑ i, S.weight i) = 1 - S.m := by
  have he := S.high_eq S.L.ak
  simp only [high,sub_self,zero_mul,sub_zero,one_mul,div_one] at he
  rw [he,m,eq_sub_iff_add_eq,← add_div,add_comm]
  exact div_self S.gp.ne'

theorem grow {y : ℝ} (hy : y < S.L.k) (hr : S.L.r ≠ y) :
    S.G y = S.g₀ * S.total (y - S.a) := by
  have h₀ := S.gp
  have h₁ := sub_pos.mpr S.L.ra
  have h₂ := sub_ne_zero.mpr hr.symm
  have he : 1 + (y - S.a) * S.p = (y - S.L.r) / (S.a - S.L.r) := by
    rw [p]
    field_simp
    ring
  rw [total,S.high_eq hy,mul_add,mul_div_cancel₀ _ h₀.ne',he,m,G,Frame.Resolution.G]
  congr 1
  field_simp

theorem at_b : S.G S.b = S.g₀ * S.total S.B :=
  S.grow (S.L.bk S.mark) (S.L.rb S.mark).ne

theorem at_s : S.L.P₂ = S.g₀ * S.total S.t :=
  S.R.at_s.symm.trans (S.grow (S.L.sv.trans S.L.vk) S.L.rs.ne)

theorem sum_price : S.p * (1 - S.t) * S.high S.t < S.m := by
  rw [t,S.high_eq (S.L.sv.trans S.L.vk),m,p]
  rw [← show S.L.u - S.L.s = 1 - (S.L.s - S.a) from S.us]
  have h₁ := S.gp
  have h₂ := sub_pos.mpr S.L.ra
  field_simp
  convert S.R.budget using 1
  ac_rfl

theorem left_test {d : ℝ} (hd : S.n ≤ d) (hp : d < S.p) :
    (S.p - d) * S.high (-(1 / d)) ≤ d * S.m := by
  have ha := S.L.ap
  have h₀ := S.gp
  have hd' := S.np.trans_le hd
  have h₁ := sub_pos.mpr S.L.ra
  have hx : 0 ≤ S.a - 1 / d := sub_nonneg.mpr ((div_le_iff₀ hd').mpr (by
    rw [n,div_le_iff₀ ha] at hd
    linarith only [hd]))
  have hr : S.a - 1 / d < S.L.r := by
    rw [p,lt_div_iff₀ h₁] at hp
    rw [sub_lt_comm,lt_div_iff₀ hd']
    linarith only [hp]
  have hk := hr.trans (S.L.ru.trans (S.L.uv.trans S.L.vk))
  have hs := S.R.sign hx hr
  rw [show -(1 / d) = (S.a - 1 / d) - S.a by ring,S.high_eq hk,p,m]
  field_simp
  have ht := mul_nonneg hd'.le hs
  field_simp at ht
  rw [mul_comm d S.a] at ht
  linarith only [ht]

end Site

end
end SPR.N9.Billing

