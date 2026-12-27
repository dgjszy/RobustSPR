import SPR.N8.TailPeak.Costs

/-!
# Using the interlacing of the four early distances
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

def cap (m b u : ℝ) :=
  m * (m + 1 - 2 * P.p₀) + 2 * (m + b - P.p₀) * u + 2 * P.ℓ * (m + u - P.p₀)

theorem squareGap :
    P.I ^ 2 - P.H ^ 2 + P.C ^ 2 - P.R ^ 2 ≤ 2 * P.B * P.gap - P.gap ^ 2 := by
  have hc := mul_nonneg (sub_nonneg.mpr P.IB.le) P.gap_p.le
  unfold gap at hc ⊢
  linarith only [hc,
    mul_pos (sub_pos.mpr P.RC) (sub_pos.mpr P.CH)]

theorem cap_bend (m : ℝ) : P.bend m ≤ P.cap m P.B P.gap := by
  unfold bend pace cap
  linarith only [P.squareGap]

def V (m : ℝ) := m*(m-1)-2*P.e*(m+P.A-1)+2*P.ℓ*(m-1-P.e)

theorem cap_full (m : ℝ) : P.cap m P.A (P.A - 1) = P.V m := by
  unfold cap V e
  ring

theorem cap_pos {m : ℝ} (h : 0 < P.bend m) (hm : 0 ≤ m) : P.e < m - 1 := by
  have hp := h.trans_le (P.cap_bend m)
  unfold cap at hp
  by_contra! hn
  have he := P.ep
  unfold e at hn he
  have hd : 2*(m+P.B-P.p₀)*P.gap < 2*(P.A-1) := by
    linarith only [P.gap_b,P.BA,
      mul_le_mul_of_nonneg_right (show m+P.B-P.p₀ ≤ 1 by linarith only [hn,P.BA]) P.gap_p.le]
  have hh := mul_neg_of_pos_of_neg P.ℓp
    (show m+P.gap-P.p₀ < 0 by linarith only [hn,P.gap_b,P.BA])
  by_cases h₁ : 1 ≤ m
  · linarith only [hp,hd,hh,mul_le_mul_of_nonneg_left hn hm,
      mul_nonneg (sub_nonneg.mpr h₁) (sub_pos.mpr P.Ap).le,
      mul_nonneg hm (sub_nonneg.mpr h₁)]
  · have hs : m+P.B-P.p₀ < m := by linarith only [P.BA,he]
    linarith only [hp,hh,mul_le_mul_of_nonneg_right hs.le P.gap_p.le,
      mul_le_mul_of_nonneg_left (show m+1-2*P.p₀+2*P.gap ≤ 0 by
        linarith only [P.BA,he,h₁,P.gap_b]) hm]

end Point

end
end SPR.N8.TailPeak
