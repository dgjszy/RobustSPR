import SPR.N9.FreeUnit.Roots
import SPR.N9.FreeUnit.Risk

/-!
# The mass estimate remains valid at any positive lower bound for c
-/

noncomputable section
namespace SPR.N9.FreeUnit.Chart
open FreePin FreePin.Layout Terminal Terminal.Frame
variable (V : Chart)

theorem mass_lower {d : ℝ} (hd : 0 < d) (hc : d ≤ V.c) :
    V.μ * (2 * d + V.η + 2 * d * V.η / V.q) * V.i < d * V.i + V.ξ * (V.i - d) := by
  have h := mul_lt_mul_of_pos_right
    ((mul_lt_of_lt_one_left V.ηp V.μo).trans V.ηξ) V.ip
  have ha := mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr hc)
  have hb := mul_lt_mul_of_pos_left V.mass_slope hd
  apply lt_of_mul_lt_mul_left _ V.cp.le
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [ha,hb]

theorem mass_quotient {d : ℝ} (hd : 0 < d) (hc : d ≤ V.c) :
    V.μ * (2 + V.η * (1 / d + 2 / V.q)) < 1 + V.ξ * (1 / d - 1 / V.i) := by
  have h := V.mass_lower hd hc
  have := V.qp
  have := V.ip
  field_simp at h ⊢
  linarith only [h]

theorem c_den (h : 1 ≤ 2 * V.μ) :
    0 < 4 * (2 * V.μ - 1) + 2 * (1 - V.μ) ^ 2 :=
  add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sub_nonneg.mpr h))
    (mul_pos (by norm_num) (pow_pos (sub_pos.mpr V.μo) 2))

theorem c_disc (h : 1 ≤ 2 * V.μ) :
    V.π * (1 - (1 - V.μ) ^ 2 / (4 * (2 * V.μ - 1) + 2 * (1 - V.μ) ^ 2)) < V.c := by
  rw [mul_sub,mul_one,sub_lt_comm,← mul_div_assoc,lt_div_iff₀ (V.c_den h)]
  linarith only [V.disc_bound h]

theorem delta_limit : V.Δ < V.ξ := by
  have h := V.src.increment_pos.trans V.src.increment_lt
  rw [Δ,ξ,loc]
  exact div_lt_div_of_pos_right (by linarith only [h]) V.pos


end SPR.N9.FreeUnit.Chart
end
