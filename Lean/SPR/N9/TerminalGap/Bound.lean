import SPR.N9.TerminalGap.Drop

/-!
# Uniform bound for either sign of the secant

Only the two endpoint values, both exact quadratic Taylor formulas
and the two lower bounds on slope enter this estimate.
-/
namespace SPR.N9.TerminalGap
noncomputable section
variable {x y s d P Q A B k : ℝ}

theorem both {M : ℝ} (hx : 0 < x) (hxy : x < y) (hs : 0 < s)
    (hp : 0 < P) (hq : 0 < Q) (hk : 0 < k)
    (hc : Q * (x + s) < P * (y + s))
    (he : Q = P + (y - x) * (P * A + (y - x) * k))
    (hf : P = Q - (y - x) * (Q * B - (y - x) * k))
    (hM : 1 / ((x + s) * (y + s)) ≤ M)
    (hprod : A < 0 → B < 0 → A * B < M) :
    A - B ≤ (y-x) * M := by
  have hy := hx.trans hxy
  have h := sub_pos.mpr hxy
  have hn := mul_pos h hk
  have hb : 0 < (y-x) * (1 / ((x+s)*(y+s))) := by positivity
  have hbig := mul_le_mul_of_nonneg_left hM h.le
  have e : P*A + (y-x)*k = Q*B - (y-x)*k := by
    apply mul_left_cancel₀ h.ne'
    linear_combination -he - hf
  rcases le_total 0 (P*A + (y-x)*k) with hr|hr
  · have h₁ : A < (P*A + (y-x)*k)/P := by
      rw [lt_div_iff₀ hp]
      linarith only [hn]
    have h₂ : (P*A + (y-x)*k)/Q < B := by
      rw [div_lt_iff₀ hq,e]
      linarith only [hn]
    have h₃ := increasing hx hxy hs hp hq hr he hc
    linarith only [h₁,h₂,h₃,hbig]
  · have ha : A < 0 := neg_of_mul_neg_right (show P*A < 0 by linarith only [hn,hr]) hp.le
    rcases le_or_gt A B with hh|hh
    · linarith only [hh,hb,hbig]
    have hb' := hh.trans ha
    have left := decreasing hp hq hxy hk hb' he hf
    exact (left.trans (mul_lt_mul_of_pos_left
      (hprod ha hb') h)).le

theorem bound (hx : 0 < x) (hxy : x < y) (hs : 0 < s) (hd : 0 < d)
    (hxy' : x * y ≤ d ^ 2) (hp : 0 < P) (hq : 0 < Q) (hk : 0 < k)
    (hc : Q * (x + s) < P * (y + s))
    (he : Q = P + (y - x) * (P * A + (y - x) * k))
    (hf : P = Q - (y - x) * (Q * B - (y - x) * k))
    (hu : 1 / x - 2 / (x + d) - 2 / (x + s) < A)
    (hv : 1 / y - 2 / (y + d) - 2 / (y + s) < B) :
    A - B ≤ (y-x) * (4 / ((x+s)*(y+s))) := by
  apply both hx hxy hs hp hq hk hc he hf
  · have hy := hx.trans hxy
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · exact fun ha hb => falling hx hxy hd hs hxy' ha hb hu hv

end
end SPR.N9.TerminalGap
