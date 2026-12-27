import SPR.N9.Opposed.Long

/-!
# A bound on the cubic power sum with the same first derivative
-/

namespace SPR.N9.Opposed

noncomputable section


open Real

namespace Ends

variable {h : Window} (e : Ends h) {w : Weights}


private theorem cubic_floor {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    -(2/5)*t^3 ≤ x*(x^2-t^2) := by
  have hi : 0 ≤ 60*x^2-65*x*t+18*t^2 := by
    linarith only [sq_nonneg (24*x-13*t),sq_nonneg t]
  linarith only [mul_nonneg ht.le hi,mul_nonneg hx.le (sq_nonneg (3*x-2*t))]

theorem cubic (hd : w.first h.T + e.δ = e.γ 1) :
    3*e.a*(e.a^2-h.T^2)-1+h.T^2-2*h.T^3/5+e.δ*h.T^2 ≤
      e.γ 3 - w.first h.T*h.T^2 := by
  have hy := h.tp.trans e.Tr
  have hq := e.ap.trans e.aq
  have hi := e.Ta.trans (e.aq.trans e.qs)
  have h₀ := mul_pos (sub_pos.mpr e.ra)
    (show 0 < e.a^2+e.a*e.r+e.r^2-h.T^2 by
      linarith only [pow_lt_pow_left₀ e.Ta h.tp.le (by decide : 2 ≠ 0),
        sq_nonneg e.r,mul_pos e.ap hy])
  have h₁ := mul_pos (sub_pos.mpr e.aq)
    (show 0 < e.a^2+e.a*e.q+e.q^2-h.T^2 by
      linarith only [pow_lt_pow_left₀ e.Ta h.tp.le (by decide : 2 ≠ 0),
        sq_nonneg e.q,mul_pos e.ap hq])
  have h₂ := mul_pos (sub_pos.mpr e.st)
    (show 0 < 1+e.s+e.s^2-h.T^2 by
      linarith only [pow_lt_pow_left₀ hi h.tp.le (by decide : 2 ≠ 0),h.tp.trans hi])
  simp only [γ,pow_one] at hd ⊢
  linarith only [h₀,h₁,h₂,cubic_floor e.νp h.tp,congrArg (fun x ↦ x*h.T^2) hd]

theorem cubic' (hd : w.first h.T + e.δ = e.γ 1) {d : ℝ}
    (hl : d ≤ e.δ) (hu : d ≤ 1) (ha : 4 / 5 < e.a) :
    -1+e.a^2-2*e.a^3/5+d*e.a^2 < e.γ 3 - w.first h.T*h.T^2 := by
  have hi := mul_pos (sub_pos.mpr (pow_lt_pow_left₀ e.Ta h.tp.le (by decide : 2 ≠ 0)))
    (show 0 < 3*e.a-1-d by linarith only [ha,hu])
  linarith only [e.cubic hd,mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg h.T),hi,
    pow_lt_pow_left₀ e.Ta h.tp.le (by decide : 3 ≠ 0)]

end Ends

end
end SPR.N9.Opposed

