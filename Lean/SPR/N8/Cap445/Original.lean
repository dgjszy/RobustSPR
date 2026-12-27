import SPR.N8.Cap445.Above
import SPR.N8.Cap445.Low

/-!
# Coverage of the original terminal comparison, including both threshold equalities
-/

namespace SPR.N8.Cap445

noncomputable section

open Chart

variable {s t z d l σ : ℝ} {a c e : ℕ}

private theorem cut {r : ℝ} (hr : 0 ≤ r) (h : 1 + r ≤ 4 * (r + σ))
    (hc : (r + σ) * (t - 2 * r * s + r ^ 2) ≤ (1 + r) ^ 3) :
    t ≤ 4 + 2 * r * (s + 4) + 3 * r ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < r + σ by linarith only [hr, h])
  linear_combination hc + (1 + r) ^ 2 * h

theorem region (h : Box z s t d l) (ha : (a, c, e) ∈ refined)
    (hp : 6 ≤ (a : ℝ)) (he : 0 < (e : ℝ)) (hs : 0 < s)
    (hσ : 0 < σ) (hl : l ≤ maxLen a s) (hb : l * a * t ≤ 20)
    (hw : (a : ℝ) * l * (1 - σ) ≤ 20 * σ * (1 - l))
    (hc : ∀ r, d ≤ r → (r + σ) * (t - 2 * r * s + r ^ 2) ≤ (1 + r) ^ 3) :
    original z s t d l ≤ (c : ℝ) / e := by
  have h₀ : 0 < (a : ℝ) := by linarith only [hp]
  rcases le_or_gt t 4 with ht | ht
  · exact under h ha h₀ he hs ht hl
  rcases le_or_gt (1 + d) (4 * (d + σ)) with hd | hd
  · exact above_bound h ha hp he hs ht hl hb (cut h.dp hd (hc d le_rfl))
  have ht' : 0 < 1 - 4 * σ := by linarith only [hd, h.dp]
  let v := (4 * σ) / (1 - 4 * σ)
  have hv : 0 ≤ v := (div_pos (by positivity) ht').le
  have hv' : v * (1 - 4 * σ) = 4 * σ := div_mul_cancel₀ _ ht'.ne'
  have h₁ : pitch v = (1 - 4 * σ) / 3 := by
    unfold pitch
    rw [div_eq_iff (by positivity)]
    linarith only [hv']
  have h₂ : edge v = 2 + 3 * pitch v := by unfold edge pitch; field_simp; ring
  have h₃ : d ≤ pitch v := by linarith only [hd, h₁]
  have h₄ := cut (h.dp.trans h₃) (by linarith only [h₁] : 1 + pitch v ≤ 4 * (pitch v + σ))
    (hc _ h₃)
  apply first_region h ha h₀ he hs hv
  · rw [lowLen, le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ ht'
    linear_combination 4 * hw + (20 * l + 3 * a * l - 20) * hv'
  · rw [h₂]
    linarith only [h₄]

end
end SPR.N8.Cap445
