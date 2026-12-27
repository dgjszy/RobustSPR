import SPR.N8.Triple.Envelope

/-!
# The common nine-eighths estimate
-/

namespace SPR.N8.Triple

open Polynomial

noncomputable section

namespace Envelope

variable (E : Envelope)

theorem sharp : E.Y < E.z * E.T + 65 / 64 := by
  by_cases h : E.T ≤ E.L
  · linarith only [(E.large h).1]
  let A := E.z*E.T+65/64
  have ha : 0 < A := by
    have hz := E.hz
    have ht : 0 < E.T := by linarith only [E.ht]
    unfold A
    positivity
  have hl := E.pos
  by_contra! hn
  change A ≤ E.Y at hn
  have hg : E.g ≤ 1/A+(E.T-E.L)/E.L := by
    have hh : E.g ≤ 1/E.Y+(E.T-E.L)/E.L := by
      have hy := E.yp
      field_simp
      linarith only [E.rate,mul_nonneg E.hc hl.le]
    exact hh.trans (add_le_add_left (one_div_le_one_div_of_le ha hn) _)
  have hm := hn.trans (E.mean.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ 1+E.g/3 by have := E.hg; positivity)
      (add_le_add_right (div_le_div_of_nonneg_right hg (by norm_num : (0:ℝ) ≤ 3)) 1) 3)
        (mul_pos E.hz hl).le))
  have hh : 27*A^4*E.L^2 ≤ E.z*((E.T+2*E.L)*A+E.L)^3 := by
    field_simp at hm
    linarith only [hm]
  have hp := positive E.ht (sub_nonneg.mpr (not_le.mp h).le)
    (show E.T-E.L < 1 by linarith only [E.hl]) E.hz E.hz'
  unfold lhs at hp
  unfold A at hh
  linarith only [hp,hh]

theorem nine : E.Y < E.z * E.T + 9 / 8 := by linarith only [E.sharp]

end Envelope

end
end SPR.N8.Triple
