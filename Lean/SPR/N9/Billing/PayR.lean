import SPR.N9.Billing.Width
import SPR.N9.Billing.Upper

/-!
# Paying the first mark out of its actual low residue
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


theorem supply :
    S.C * S.a * S.j S.a * S.U S.L.r <
      S.d₀ * S.t * S.L.r * (S.L.c - S.L.r) * S.j S.L.r := by
  have he := S.L.floor.trans S.L.ceiling
  have h₁ := S.L.ap
  have h₂ := S.L.rp
  have h₃ := sub_pos.mpr S.L.ac
  have h₄ := sub_pos.mpr S.L.rc
  have h₅ := S.jp S.L.ad
  have h₆ := S.jp (S.L.rv.trans S.L.vd)
  have eq (x : ℝ) : S.L.J x = 1 / S.j x := by rw [j,ψ,Frame.J,one_div,inv_div]
  rw [eq,eq] at he
  change _ / _ < (S.d₀ / S.a) * (S.t / S.C) * (1 / S.j S.a) at he
  have h₇ := S.Cp
  rw [U]
  field_simp at he
  convert he using 1 <;> simp only [sub_eq_add_neg] <;> ac_rfl

theorem ratio₁ :
    (S.L.ξ - S.a) * (S.b - S.L.r) < S.B * (S.L.ξ - S.L.r) := by
  rw [B]
  linarith only [mul_pos (sub_pos.mpr S.L.ra) (sub_pos.mpr (S.L.ξb S.mark))]
theorem ratio₂ :
    (S.L.A - S.a) * (S.L.v - S.L.r) < (S.L.v - S.a) * (S.L.A - S.L.r) := by
  linarith only [mul_pos (sub_pos.mpr S.L.ra) (sub_pos.mpr S.L.Av)]

theorem pay_r :
    S.C * S.odd S.a * S.d₀ * (S.b - S.L.r) * (S.L.v - S.a) <
      S.L.start * S.d₀ * S.t * S.B * (S.L.u - S.L.r) := by
  have h₁ := sub_pos.mpr (S.L.rb S.mark)
  have h₂ := S.Up S.L.ru
  have h₃ := sub_pos.mpr (S.L.ru.trans (S.L.ui.trans S.L.iA))
  have h₄ := S.L.va
  have ha := S.dp
  have hr := S.L.rp
  have hs := sub_pos.mpr S.L.rc
  have hp := S.jp (S.L.rv.trans S.L.vd)
  have hx := sub_pos.mpr S.L.aξ
  have hy := sub_pos.mpr S.L.aA
  have hz := sub_pos.mpr S.L.rξ
  have hq := sub_pos.mpr S.L.rv
  have hc := S.Cp
  have ht := S.tp
  have hb := S.Bp
  have he := mul_lt_mul S.ratio₁ S.ratio₂.le (mul_pos hy hq) (mul_pos hb hz).le
  have hw := mul_lt_mul S.supply he.le (mul_pos (mul_pos hx h₁) (mul_pos hy hq))
    (mul_pos (mul_pos (mul_pos (mul_pos ha ht) hr) hs) hp).le
  have hu := S.upper
  rw [S.at_a] at hu
  have hu' := mul_lt_mul_of_pos_right hu (mul_pos (mul_pos (mul_pos hc h₂) h₁) hq)
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos h₂ h₄) hq).le
  have he' : S.L.start * S.U S.L.r * ((S.L.u - S.L.r) * (S.L.v - S.L.r)) =
      S.L.r * (S.L.c - S.L.r) * S.j S.L.r * (S.L.ξ - S.L.r) * (S.L.A - S.L.r) := by
    rw [← S.start_eq,sq,U,mul_assoc]
  linear_combination hu' + hw - S.d₀ * S.t * S.B * (S.L.v - S.a) * he'

theorem m_bound :
    S.M / S.B < S.m * S.t * S.V * (1 + S.p) / (S.p * (1 + S.B * S.p)) := by
  have h₁ := S.dp
  have h₂ := S.Bp
  have h₃ := S.gp
  have h₄ := S.L.va
  have h₅ := sub_pos.mpr (S.L.rb S.mark)
  have he : 1 + S.B * S.p = (S.b - S.L.r) / S.d₀ := by
    rw [B,p,d₀]
    have hx := sub_pos.mpr S.L.ra
    field_simp
    ring
  have hu : 1 + S.p = (S.L.u - S.L.r) / S.d₀ := by
    rw [p,d₀]
    have hx := sub_pos.mpr S.L.ra
    field_simp
    linarith only [S.ueq]
  rw [he,hu,M,m,V]
  change _ < S.L.start / S.d₀ / S.g₀ * S.t * (1 / (S.L.v - S.a)) * ((S.L.u - S.L.r) / S.d₀) /
    ((1 / S.d₀) * ((S.b - S.L.r) / S.d₀))
  field_simp
  have hf := S.pay_r
  apply lt_of_mul_lt_mul_right _ h₁.le
  convert hf using 1 <;> simp only [sub_eq_add_neg] <;> ac_rfl

end Site

end
end SPR.N9.Billing

