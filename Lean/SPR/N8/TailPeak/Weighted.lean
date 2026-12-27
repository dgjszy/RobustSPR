import SPR.N8.TailPeak.Pick
import SPR.N8.TailPeak.Ends

/-!
# Eliminating the earlier levels using the displaced reading
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

set_option maxHeartbeats 1200000 in
-- Products of the individual factor bounds have up to eight factors.
theorem weighted {Z U k : ℝ} (hz : P.p₀ < Z) (hu : 0 < U) (hc : U < P.curve)
    (hg : 5 / 2 ≤ P.G) (hl : P.L.val (P.earlier Z) / P.L.val P.t ≤ k) :
    ∃ i : Fin 5, 0 < P.bend (4 - i.val) ∧ ∃ b, 1 ≤ b ∧ b < P.A ∧
      U * (Z - 1) * (Z - P.p₀) * (Z + P.ℓ) * zed Z ^ i.val <
        (Z - P.A) ^ 2 * zed Z ^ 2 * k * (Z - b) * P.cap (4 - i.val) b (b - 1) := by
  have ha := P.Ap₀.trans hz
  have hh := P.Ap.trans ha
  have hx := zero_lt_one.trans hh
  obtain ⟨i,hi,hh'⟩ := P.chooseIndex hz hu hc hg
  obtain ⟨b,hb,hb',he⟩ := P.ends (m := 4-i.val) ha
  refine ⟨i,hi,b,hb,hb',?_⟩
  have hp := sub_pos.mpr (P.BA.trans ha)
  have hs := add_pos hp P.gap_p
  have h₀ := sub_pos.mpr hh
  have h₁ := sub_pos.mpr hz
  have h₂ := add_pos hx P.ℓp
  have hk := (div_nonneg (P.L.nn (P.hpos.trans (P.range' hz).1).le) P.lp.le).trans hl
  have hz' : 0 < zed Z := div_pos h₀ hx
  have hn : U*(Z-P.B)*(Z-P.B+P.gap)*(Z-P.p₀)*(Z+P.ℓ)*zed Z^i.val <
      (Z-P.B)^2*(Z-P.A)^2*zed Z^2*k*P.cap (4-i.val) P.B P.gap := by
    have h := mul_le_mul_of_nonneg_right (P.loss ha)
      (show 0 ≤ U*(Z-P.p₀)*(Z+P.ℓ)*zed Z^i.val by positivity)
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul hl (P.cap_bend _) hi.le hk)
      (show 0 ≤ (Z-P.B)^2*(Z-P.A)^2*zed Z^2 by positivity)
    linarith only [h,h',hh']
  apply lt_of_mul_lt_mul_left _ (mul_pos hp hs).le
  linarith only [mul_lt_mul_of_pos_right hn h₀,mul_le_mul_of_nonneg_right he
    (show 0 ≤ (Z-P.B)*(Z-P.A)^2*zed Z^2*k by positivity)]

end Point

end
end SPR.N8.TailPeak
