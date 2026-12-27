import SPR.N9.Envelope.Divide

/-!
# A late descending chord gives a strict earlier quadratic majorant

Only nonnegativity at the first right pole is used. The two right
poles can coincide, and no sign at the second pole is needed.
-/

namespace SPR.N9.Envelope

open Polynomial

variable {p s : ℝ[X]} {a t x y g j : ℝ}

private theorem ratio_affine (hs : s.natDegree ≤ 1)
    (hx : x < y) (hy : y < g) (hg : 0 ≤ s.eval g) :
    s.eval x / (g-x) ≤ s.eval y / (g-y) := by
  have hh : s = C (s.coeff 0) + C (s.coeff 1) * X := by
    convert s.as_sum_range_C_mul_X_pow' (n := 2) (Nat.lt_succ_of_le hs) using 1
    simp [Finset.sum_range_succ]
  rw [div_le_div_iff₀ (sub_pos.mpr (hx.trans hy)) (sub_pos.mpr hy)]
  have hm := mul_nonneg hg (sub_nonneg.mpr hx.le)
  rw [hh] at hm ⊢
  simp only [eval_add,eval_mul,eval_X,eval_C] at hm ⊢
  linarith only [hm]

private theorem split_value
    (he : p - model p g j a * poles g j = (X - C a) ^ 2 * s)
    (ht : t < g) (hj : g ≤ j) :
    value p g j t = (model p g j a).eval t + (t-a)^2 * (s.eval t / (g-t)) / (j-t) := by
  have hh := congrArg (eval t) he
  simp only [eval_sub,eval_mul,eval_poles,eval_pow,eval_X,eval_C] at hh
  have h₁ := sub_pos.mpr ht
  have h₂ := sub_pos.mpr (ht.trans_le hj)
  rw [value,eval_poles]
  field_simp
  linarith only [hh]

private theorem ascending (htop : 0 ≤ p.coeff 4) (hd : 0 ≤ slope p g j a)
    (hs : s.natDegree ≤ 1) (he : p - model p g j a * poles g j = (X - C a) ^ 2 * s)
    (ha : a < x) (hx : x < y) (hy : y < g) (hj : g ≤ j)
    (hg : 0 ≤ s.eval g) (hn : 0 ≤ s.eval x / (g - x)) :
    value p g j x ≤ value p g j y := by
  rw [split_value he (hx.trans hy) hj,split_value he hy hj,eval_model,eval_model]
  have h₁ := ratio_affine hs hx hy hg
  have h₂ := sub_pos.mpr ha
  have h₃ := sub_pos.mpr (hy.trans_le hj)
  have h₄ := sub_le_sub_left hx.le j
  have h₅ := sub_le_sub_right hx.le a
  apply add_le_add
  · gcongr
  have h₆ : 0 ≤ s.eval y / (g-y) := hn.trans h₁
  gcongr ?_ ^ 2 * ?_ / ?_

/-- The tangent plus the true leading term strictly majorizes all
readings up to and including the left end of the falling chord. -/
theorem majorant (hd : p.natDegree ≤ 4) (htop : 0 ≤ p.coeff 4)
    (hg : 0 ≤ p.eval g) (hs : 0 ≤ slope p g j a)
    (hat : a < t) (htx : t ≤ x) (hxy : x < y) (hy : y < g) (hj : g ≤ j)
    (hl : value p g j y < value p g j x) :
    value p g j t < value p g j a + slope p g j a * (t-a) + p.coeff 4 * (t-a)^2 := by
  have hax := hat.trans_le htx
  have hxg := hxy.trans hy
  have hag := hax.trans hxg
  have htg := htx.trans_lt hxg
  obtain ⟨s,h₁,h₂⟩ := divide hd hag hj
  have hh : 0 ≤ s.eval g := by
    have hr := congrArg (eval g) h₂
    simp only [eval_sub,eval_mul,eval_pow,eval_poles,eval_C,eval_X,sub_self,zero_mul,mul_zero,
      sub_zero] at hr
    exact nonneg_of_mul_nonneg_right (hr ▸ hg) (sq_pos_of_pos (sub_pos.mpr hag))
  have h₃ : s.eval x / (g-x) < 0 := by
    by_contra! hn
    exact hl.not_ge (ascending htop hs h₁ h₂ hax hxy hy hj hh hn)
  have h₄ : s.eval t / (g-t) < 0 := by
    rcases htx.eq_or_lt with he|he
    · exact he.symm ▸ h₃
    exact (ratio_affine h₁ he hxg hh).trans_lt h₃
  rw [split_value h₂ htg hj,eval_model,add_lt_iff_neg_left]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos (sub_pos.mpr hat)) h₄)
    (sub_pos.mpr (htg.trans_le hj))

end SPR.N9.Envelope

