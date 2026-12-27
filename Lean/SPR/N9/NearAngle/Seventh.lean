import SPR.N9.NearAngle.Early

/-!
# Transfer the same high bid to the seventh spectral row
-/

noncomputable section
namespace SPR.N9.FreeRate.View
open Terminal Terminal.Frame Polynomial
variable (V : View)

def factorY := V.atN V.m * V.E / (V.z * V.δ)

theorem factor_pos : 0 < V.factorY :=
  div_pos (mul_pos V.b_high_pos V.ep') (mul_pos V.z_pos (one_pos.trans V.δ1))

theorem grade : V.factorY = V.high V.m / V.δ := by
  have hz := V.z_pos
  have hd := one_pos.trans V.δ1
  unfold factorY high atN E z
  field_simp

namespace Secant
variable {V : View} {s : ℝ} (H : V.Secant s)
include H

theorem seventh_charge :
    (V.n - V.h) * V.high V.m * (V.δ - V.y) < V.N * (V.y - V.h) * V.target s V.y := by
  have ht := mul_lt_mul_of_pos_right (V.high_h V.mp.le (le_max_right _ _))
    (sub_pos.mpr V.yδ)
  apply ht.trans_le
  rw [target,← mul_div_assoc,le_div_iff₀ V.aq_pos,div_mul_eq_mul_div,
    div_mul_eq_mul_div,div_le_iff₀ (sub_pos.mpr V.ky)]
  have he := H.seventh
  rw [← mul_div_assoc,div_le_iff₀ (sub_pos.mpr V.ky)] at he
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr V.hy.le)]

theorem seventh_bound :
    (V.n - V.h) * V.factorY * ((V.δ - V.n) / (V.p - V.n)) <
      (V.y - V.h) * ((V.y - V.γ + V.target s V.y) / (V.p - V.y)) := by
  have h₁ := sub_pos.mpr V.hn
  have h₂ := sub_pos.mpr V.hy
  have h₃ := sub_pos.mpr V.yδ
  have hp := sub_pos.mpr V.yp
  have hn := sub_pos.mpr V.np'
  have h₄ : (V.δ - V.n) / (V.p - V.n) < (V.δ - V.y) / (V.p - V.y) := by
    rw [div_lt_div_iff₀ hn hp]
    linarith only [mul_pos (sub_pos.mpr V.ny) (sub_pos.mpr V.pδ)]
  have h₅ := mul_pos V.b_high_pos (div_pos V.ep' V.z_pos)
  have hc : 0 < V.target s V.y :=
    pos_of_mul_pos_right ((mul_pos (mul_pos h₁ h₅) h₃).trans H.seventh_charge)
      (mul_pos V.Np h₂).le
  refine (mul_lt_mul_of_pos_left h₄ (mul_pos h₁ V.factor_pos)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right hp,V.grade,
    ← mul_div_assoc,div_mul_eq_mul_div,div_lt_iff₀ (one_pos.trans V.δ1)]
  have ht := mul_lt_mul_of_pos_left V.Nδ (mul_pos h₂ hc)
  have he := mul_pos (mul_pos h₂ (sub_pos.mpr (V.γn.trans V.ny))) (one_pos.trans V.δ1)
  linarith only [ht,he,H.seventh_charge]

end Secant

end SPR.N9.FreeRate.View
end
