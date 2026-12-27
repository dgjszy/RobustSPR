import SPR.N9.Chord12.Blend

/-!
# The third reading at the true odd root
-/
namespace SPR.N9.Chord12
noncomputable section

open SPR.N8
variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem at_root {r m n u w z : ℝ} (hr : 0 < r) (ha : r < a)
    (hab : a < b) (hu : b < u) (hc : u < c) (hm : c < m)
    (hw : m < w) (hz : w < z) (hn : z < n) :
    0 ≤ bend a b c (price r m n u c w z) := by
  have hb := hu.trans hc
  have h₀ := hu.trans (hc.trans hm)
  have h₁ := h₀.trans hw
  have h₂ := h₁.trans hz
  let F (t : ℝ) := first r t * ((u-t)/(m-t)) * (w-t) * ((z-t)/(n-t))
  have he (t : ℝ) : price r m n u c w z t = (c-t)*F t := by
    unfold price F
    simp only [div_eq_mul_inv,mul_inv_rev]
    ac_rfl
  have hx := first_drop hr ha hab
  have hp := div_pos (hr.trans (ha.trans hab)) (sub_pos.mpr (ha.trans hab))
  have hp' : 0 < first r b := hp
  have hj := div_pos (sub_pos.mpr hu) (sub_pos.mpr h₀)
  have h₃ := mul_le_mul hx (step_ratio hab hu (hc.trans hm)) hj.le (hp'.le.trans hx)
  have h₄ := mul_le_mul h₃ (sub_le_sub_left hab.le w) (sub_pos.mpr h₁).le
    ((mul_pos hp' hj).le.trans h₃)
  have hf : F b ≤ F a := mul_le_mul h₄ (step_ratio hab h₂ hn)
    (div_pos (sub_pos.mpr h₂) (sub_pos.mpr (h₂.trans hn))).le
    ((mul_pos (mul_pos hp' hj) (sub_pos.mpr h₁)).le.trans h₄)
  rw [bend,he,he,he]
  linarith only [mul_nonneg (mul_pos (sub_pos.mpr hb) (sub_pos.mpr (hab.trans hb))).le
    (sub_nonneg.mpr hf)]

end
end SPR.N9.Chord12
