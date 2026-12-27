import SPR.N8.Short33.Payment
import SPR.N8.Short33.Observation

/-!
# The gain discount in the short interval
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

def w := R.C / (R.q - 1)
def U₀ := R.z / R.C
def lowA := 10 / (10 + 7 * R.w)

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem wp : 0 < R.w := div_pos H.Cp (sub_pos.mpr H.q1)
theorem w1 : R.w < 1 :=
  (div_lt_one (sub_pos.mpr H.q1)).mpr (sub_lt_sub_right H.dq _)
theorem Upos : 0 < R.U₀ := div_pos H.zp H.Cp
theorem U1 : R.U₀ < 1 := (div_lt_one H.Cp).mpr H.zC
theorem lowA_pos : 0 < R.lowA := by have hw := H.wp; unfold Frame.lowA; positivity

theorem small_B (hc : R.C ≤ 1) : 5 * R.B ≤ 3 * R.C := by
  apply (mul_le_mul_of_nonneg_left H.B_max (by norm_num : (0:ℝ) ≤ 5)).trans
  have hz := H.zp
  have hn := H.np
  have ht := H.Cp
  have h : 0 < 3 * R.n + 3 * R.C - R.z := by linarith only [H.zC, H.np, H.Cp]
  unfold Frame.B₀
  field_simp
  have he := mul_pos (sub_pos.mpr H.zC) h
  have h₁ := mul_nonneg hz.le (sub_nonneg.mpr hc)
  unfold Frame.z at *
  linarith only [he, h₁]

theorem small_κ (hc : R.C ≤ 1) : 6 * R.κ ≤ R.q := by
  have ht := H.Cp
  have hn := H.np
  have he : R.κ ≤ R.C ^ 2 / (1 + 2 * R.C) := by
    unfold Frame.κ
    field_simp
    have hh := mul_pos (sub_pos.mpr H.zC) (add_pos one_pos H.Cp)
    unfold Frame.z at *
    linarith only [hh]
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6)).trans
  have h : 1 + R.C < R.q := by unfold Frame.C; linarith only [H.dq]
  apply le_trans _ h.le
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (by positivity : 0 ≤ 1 + 4 * R.C)]

theorem weight_κ : 10 * R.κ ≤ 7 * R.w * R.q := by
  have hc := H.Cp
  have hn := H.np
  have hq := sub_pos.mpr H.q1
  unfold Frame.κ Frame.w
  field_simp
  have h : 0 < 7 * (R.n + R.C) - 10 * R.z := by
    linarith only [H.zC, H.Cp, show R.n = R.z + 1 by unfold Frame.z; ring]
  linarith only [mul_pos h H.qp, H.zp]

theorem low_budget (hc : R.C ≤ 1) :
    10 * (R.B + R.T / (R.q + R.τ)) ≤ 7 * (R.C + R.w * R.H) := by
  have h := div_le_div_of_nonneg_left H.Tp.le H.qp (le_add_of_nonneg_right H.τp)
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right h R.B) (by norm_num)) _
  have hq := H.qp
  field_simp
  linarith only [mul_le_mul_of_nonneg_left H.weight_κ H.Hp.le,
    mul_le_mul_of_nonneg_left (H.small_κ hc) H.Bp.le,
    mul_le_mul_of_nonneg_left (H.small_B hc) H.qp.le, H.T_max]

theorem low_factor (hc : R.C ≤ 1) :
    R.lowA * (R.q - R.A) / (R.q - R.i) ≤ 1 / R.f R.q := by
  have h := H.low_budget hc
  have hw := H.wp
  rw [div_le_div_iff₀ (sub_pos.mpr H.iq) H.fq, Frame.lowA, Frame.f]
  have ha := sub_pos.mpr H.Aq
  have he : R.w * (R.q - R.i) = R.C + R.w * R.H := by
    have hq := sub_pos.mpr H.q1
    unfold Frame.w Frame.H
    field_simp
    ring
  rw [← he] at h
  generalize R.T / (R.q + R.τ) = t at h ⊢
  field_simp
  linarith only [h]

end Valid

end
end SPR.N8.Tail33
