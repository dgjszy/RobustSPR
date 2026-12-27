import SPR.N9.Billing.Width
import SPR.N9.Billing.Upper

/-!
# Exact comparison at the second weak pole, without suppressing its length ratio
-/

namespace SPR.N9.Billing

noncomputable section

open Polynomial Normal SplitGain PolePair

namespace Site

variable (S : Site)


def mult := (1 - S.t * S.V) ^ 2 / ((1 + S.t * S.n) * (1 - S.t * S.D)) *
  (1 - S.t * S.K) * (1 - S.t * S.H) * (1 + S.t * S.p)
def Γ := S.mult * S.total S.t
def F := (1 - S.Γ) / S.t

theorem sbp : 0 < S.L.s - S.b := sub_pos.mpr (S.L.bs S.mark)
theorem us_pos : 0 < S.L.u - S.L.s := sub_pos.mpr S.L.su
theorem vs_pos : 0 < S.L.v - S.L.s := sub_pos.mpr S.L.sv
theorem sA_pos : 0 < S.L.A - S.L.s := sub_pos.mpr (S.L.su.trans (S.L.ui.trans S.L.iA))
theorem js : 0 < S.j S.L.s := S.jp (S.L.sv.trans S.L.vd)
theorem ja : 0 < S.j S.a := S.jp S.L.ad

theorem narrow :
    (S.L.ξ - S.a) * (S.L.A - S.a) * (S.L.s - S.b) * (S.L.u - S.L.s) <
    S.B * (S.L.s - S.L.ξ) * (S.L.A - S.L.s) := by
  have h₁ : (S.L.ξ - S.a) * (S.L.s - S.b) < S.B * (S.L.s - S.L.ξ) := by
    rw [B]
    linarith only [mul_pos (sub_pos.mpr (S.L.ξb S.mark)) (sub_pos.mpr S.L.as)]
  have h₂ : (S.L.A - S.a) * (S.L.u - S.L.s) < S.L.A - S.L.s := by
    have h₀ : S.L.u = S.a + 1 := S.L.stepEq
    rw [h₀]
    have he := mul_pos (sub_pos.mpr (S.L.ui.trans S.L.iA)) (sub_pos.mpr S.L.as)
    rw [h₀] at he
    linarith only [he]
  have he := mul_lt_mul h₁ h₂.le (mul_pos (sub_pos.mpr S.L.aA) S.us_pos)
    (mul_pos S.Bp (sub_pos.mpr S.L.ξs)).le
  linarith only [he]

theorem pay_s :
    (S.L.s - S.L.c) * S.odd S.a * S.d₀ * S.L.s * (S.L.s - S.b) * S.j S.L.s * (S.U S.a) ^ 2 <
    S.a * S.j S.a * S.L.P₂ * (S.L.s - S.L.r) * S.B * (S.L.u - S.L.s) * (S.L.v - S.L.s) ^ 2 := by
  have h₁ := sub_pos.mpr S.L.cs
  have h₂ := mul_pos S.L.sp h₁
  have h₃ := mul_pos S.sbp S.us_pos
  have h₄ := mul_lt_mul_of_pos_right S.upper (mul_pos (mul_pos h₂ S.js) h₃)
  have h₅ := mul_lt_mul_of_pos_right S.narrow (mul_pos (mul_pos S.L.ap S.ja) (mul_pos h₂ S.js))
  have he := S.end_eq
  rw [U] at he
  apply lt_of_mul_lt_mul_right _ S.us_pos.le
  linear_combination h₄ + h₅ - S.a * S.j S.a * S.B * he

theorem mult_eq :
    S.mult * S.d₀ * S.L.s * S.j S.L.s * (S.U S.a) ^ 2 =
      S.a * S.j S.a * (S.L.s - S.L.r) * (S.L.v - S.L.s) ^ 2 := by
  have aux {y : ℝ} (hy : S.a < y) :
      1 - S.t * (1 / (y - S.a)) = (y - S.L.s) / (y - S.a) := by
    have hp := sub_pos.mpr hy
    rw [t]
    field_simp
    ring
  have h₁ := S.L.ap
  have h₂ := S.L.sp
  have h₃ := S.L.va
  have h₄ := sub_pos.mpr S.L.ra
  have h₅ := sub_pos.mpr (S.L.sv.trans S.L.vd)
  have h₆ := sub_pos.mpr (S.L.sv.trans S.L.vk)
  have h₇ := sub_pos.mpr (S.L.sv.trans S.L.vh)
  have h₈ := sub_pos.mpr S.L.ad
  have he : 1 + S.t * S.n = S.L.s / S.a := by rw [n,t]; field_simp; ring
  have hf : 1 + S.t * S.p = (S.L.s - S.L.r) / (S.a - S.L.r) := by rw [p,t]; field_simp; ring
  rw [mult,he,hf,V,D,K,H,aux (S.L.au.trans S.L.uv),aux S.L.ad,aux S.L.ak,aux S.L.ah,
    j,j,ψ,ψ,d₀,S.at_a]
  field_simp

theorem upper_fee :
    S.t * S.fee - S.M < S.B * S.ℓ * (1 - S.t) * S.Γ := by
  have h₀ := mul_le_mul_of_nonneg_left S.fee_bound S.tp.le
  have h₁ : S.t * S.fee - S.M ≤ (S.L.s - S.L.c) * S.odd S.a / S.g₀ := by
    rw [M]
    rw [t] at h₀
    rw [t,C]
    simp only [mul_div_assoc]
    linarith only [h₀]
  apply lt_of_le_of_lt h₁
  have hp := S.gp
  rw [Γ,ℓ,← S.us,← S.sb]
  have h₃ := S.sbp
  have ht := S.Up S.L.au
  have hs := S.L.sp
  have hr := S.dp
  have hj := S.js
  have he := S.mult_eq
  have hf := S.pay_s
  rw [S.at_s] at hf
  field_simp
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos (mul_pos hr hs) hj) (pow_pos ht 2)).le
  linear_combination hf - S.g₀ * S.total S.t * S.B * (S.L.u - S.L.s) * he

end Site

end
end SPR.N9.Billing

