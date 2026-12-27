import SPR.N9.Opposed.Degrees

/-!
# The opposite second coefficient forces the long-distance regime
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Ends

variable {h : Window} (e : Ends h) {w : Weights}


namespace Data

variable {e} (j : e.Data w)

include j

theorem a_low : 4/5 < e.a := (h.strict_A j.high).trans (h.AC.trans e.Ca)

theorem radius (hd : 9 / 10 ≤ e.δ) : 3*h.p^2 + 9/25 < h.b^2 := by
  have ha := j.a_low
  have hx := e.quadratic' j.rate hd (by norm_num) ha
  have hg : 9/25 < e.γ 2 - w.first h.T*h.T := by
    linarith only [hx,mul_pos (sub_pos.mpr ha) (show 0 < 34/5-e.a by
      linarith only [e.at'])]
  have hy := j.curvature
  unfold k₂ X₂ at hy
  linarith only [hy,hg,w.variance h.T,pow_lt_pow_left₀ e.Hb e.Hp.le (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ e.LP e.Lp.le (by decide : 2 ≠ 0),
    pow_lt_pow_left₀ e.pm h.pp.le (by decide : 2 ≠ 0)]

theorem ranges : 3/2 < h.b ∧ h.p < 3*h.b/5 := by
  have hx : 3*h.p-h.b < e.δ := by
    unfold δ M Y
    linarith only [e.pm,e.Hb,e.LP]
  constructor
  · by_contra! he
    have hi := j.radius (by linarith only [hx,he,h.strict_p])
    linarith only [hi,sq_nonneg (h.p-4/5),h.strict_p,
      mul_nonneg (sub_nonneg.mpr he) (add_pos (show 0 < (3:ℝ)/2 by norm_num) h.bp).le]
  by_contra! he
  have hi := j.radius (by linarith only [hx,he,h.strict_p])
  linarith only [hi,mul_nonneg (sub_nonneg.mpr he)
    (add_pos h.pp (show 0 < 3*h.b/5 by have := h.bp; positivity)).le,sq_nonneg h.b]

theorem long : 6 < h.n := by
  by_contra! he
  have hs := h.six he
  linarith only [hs,h.slope,h.AC,h.lT,h.kb,h.one,h.wp,h.m₀,j.ranges.1]

theorem head : 6/7 < h.A := by
  linarith only [h.initial j.high,mul_pos (sub_pos.mpr h.one) (sub_pos.mpr j.long)]

theorem tail : 6/7 < h.p := by
  by_contra! hn
  linarith only [h.low,hn,j.long,mul_le_mul_of_nonneg_left hn h.np.le]

end Data

end Ends

end
end SPR.N9.Opposed

