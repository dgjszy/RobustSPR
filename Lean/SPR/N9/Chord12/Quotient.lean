import SPR.N9.Chord12.Inverse

/-!
# The two exceptional endpoint products
-/
namespace SPR.N9.Chord12
noncomputable section

open SPR.N8
variable {a b c : ℝ} {f g : ℝ → ℝ}

variable {r m n : ℝ}

theorem step_ratio (hab : a < b) (hb : b < m) (hm : m < n) :
    (m-b)/(n-b) ≤ (m-a)/(n-a) := by
  rw [div_le_div_iff₀ (sub_pos.mpr (hb.trans hm)) (sub_pos.mpr (hab.trans (hb.trans hm)))]
  linarith only [mul_pos (sub_pos.mpr hab) (sub_pos.mpr hm)]

theorem Falling.quotient (hab : a < b) (hbc : b < c) (hc : c < m) (hm : m < n) :
    Falling a b c (fun t => (m-t)^2/(n-t)) := by
  have e (t : ℝ) : (m-t)^2/(n-t) = (m-t)*((m-t)/(n-t)) := by ring
  have hh {u v : ℝ} (hu : u < v) (hv : v < m) :
      (m-v)^2/(n-v) ≤ (m-u)^2/(n-u) := by
    rw [e,e]
    exact mul_le_mul (sub_le_sub_left hu.le _) (step_ratio hu hv hm)
      (div_pos (sub_pos.mpr hv) (sub_pos.mpr (hv.trans hm))).le (sub_pos.mpr (hu.trans hv)).le
  refine ⟨div_pos (sq_pos_of_pos (sub_pos.mpr hc)) (sub_pos.mpr (hc.trans hm)),
    hh hab (hbc.trans hc),hh hbc hc,?_⟩
  have he (t : ℝ) (ht : t < m) :
      (m-t)^2/(n-t) = m-t-(n-m)+(n-m)^2*(1/(n-t)) := by
    have := sub_pos.mpr (ht.trans hm)
    field_simp
    ring
  have h := mul_nonneg (sq_nonneg (n-m)) (gap_price hab hbc (hc.trans hm))
  simp only [bend] at *
  rw [he _ (hab.trans (hbc.trans hc)),he _ hc,he _ (hbc.trans hc)]
  linarith only [h]

theorem split_poles (hr : 0 < r) (ha : r < a) (hab : a < b) (hbc : b < c) (hc : c < m) :
    0 ≤ bend a b c (fun t => first r t / (m-t)) := by
  have hp := sub_pos.mpr (ha.trans (hab.trans (hbc.trans hc)))
  have he (t : ℝ) (ht : r < t) (hm : t < m) :
      first r t/(m-t) = r/(m-r)*(1/(t-r)) + m/(m-r)*(1/(m-t)) := by
    have := sub_pos.mpr ht
    have := sub_pos.mpr hm
    unfold first
    field_simp
    ring
  have h₁ := mul_nonneg (div_pos hr hp).le (past hab hbc ha)
  have h₂ := mul_nonneg (div_pos (hr.trans (sub_pos.mp hp)) hp).le (gap_price hab hbc hc)
  simp only [bend] at *
  rw [he _ ha (hab.trans (hbc.trans hc)),he _ (ha.trans (hab.trans hbc)) hc,
    he _ (ha.trans hab) (hbc.trans hc)]
  linarith only [h₁,h₂]

end
end SPR.N9.Chord12
