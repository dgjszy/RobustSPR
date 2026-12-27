import SPR.N8.TailPeak.Conditions
import SPR.N8.TailPeak.Coarse
import SPR.N8.TailPeak.Bounds

/-!
# The sharper rate uses two bounds on the residual coefficients
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

open Test Test.Mode

theorem direct (k : Mode) (hk : k ≠ slow) : f k P.A = P.t / (P.t + P.y) := by
  have := sub_pos.mpr P.yt
  have := P.pos
  have := P.ypos
  rw [f,if_neg hk,div_eq_div_iff (show 0 < 2*P.A-1 by linarith only [P.Ap]).ne'
    (add_pos P.pos P.ypos).ne',A]
  field_simp; ring

theorem mainUpper (h : P.L.p ≤ P.y ^ 2) (hm : -P.y ≤ P.L.m) :
    P.L.val P.t ≤ (P.t + P.y) ^ 2 := by
  unfold Twin.Pair.val Twin.quad
  linarith only [h,mul_le_mul_of_nonneg_left hm P.pos.le]

theorem fullRates (k : Mode) (hk : k ≠ slow)
    (h : P.L.p ≤ P.y ^ 2) (hm : -P.y ≤ P.L.m) :
    f k P.A ≤ P.α ∧ f k P.A ^ 2 ≤ P.β := by
  rw [P.direct k hk,α,β,div_pow]
  constructor
  · rw [div_le_div_iff₀ (add_pos P.pos P.ypos) P.lp]
    unfold Twin.Pair.val Twin.quad
    linarith only [mul_le_mul_of_nonneg_left h P.pos.le,
      mul_le_mul_of_nonneg_left hm (mul_pos P.pos (sub_pos.mpr P.yt)).le]
  · exact div_le_div_of_nonneg_left (sq_nonneg _) P.lp (P.mainUpper h hm)

theorem reduced {s : ℝ} (hs : P.y ≤ s) (ht : s ≤ P.t)
    (h : P.L.p ≤ P.y ^ 2) (hm : -P.y ≤ P.L.m) :
    P.L.val s / P.L.val P.t ≤ ((s + P.y) / (P.t + P.y)) ^ 2 := by
  have hy := P.ypos
  have hp := P.pos
  rw [div_pow,div_le_div_iff₀ P.lp (by positivity)]
  unfold Twin.Pair.val Twin.quad
  have hn := hy.trans_le hs
  have hh := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ P.t+s+2*P.y by positivity)
  have he := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr
    (show P.y^2 ≤ P.t*s by rw [pow_two]; gcongr; exact P.yt.le))
  linarith only [mul_le_mul_of_nonneg_right hm he,mul_le_mul_of_nonneg_right h hh]

end Point

end
end SPR.N8.TailPeak
