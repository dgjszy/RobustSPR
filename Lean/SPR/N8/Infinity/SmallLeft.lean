import SPR.N8.Infinity.SmallRight

/-!
# Two uniform left-price estimates

The test at one half excludes the middle band. The test at one
quarter excludes the rest, using the lower bound 0.30 for u.
-/

namespace SPR.N8.Infinity.Model

open Set

noncomputable section

variable (M : Model)

theorem compressed {t b X Y : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hb : 0 < b)
    (h : M.chart.Price M.chart.contact t b)
    (hx : (1 - M.chart.u * t) ^ 2 * (M.chart.k + M.chart.J) ^ 3 ≤ X * M.chart.k ^ 3)
    (hy : (M.chart.k + b * t) ^ 2 ≤ Y * (M.chart.k + b)) :
    let c := M.chart
    (1 - t) * (c.k + t) * (1 - c.α) < (1 - c.α * t) ^ 2 * X * Y := by
  let c := M.chart
  let V := (1-t)*(c.k+t)*(1-c.α)
  let A := (1-c.α*t)^2
  have hh := M.relax ht h
  have hk := c.k_pos
  have hj := c.J_pos
  have hv := sub_pos.mpr ht.2
  have ht₀ := ht.1
  have ha := sub_pos.mpr c.α_lt
  have hV : 0 < V := by unfold V; positivity
  have hA : 0 ≤ A := sq_nonneg _
  have hX : 0 ≤ X := nonneg_of_mul_nonneg_left
    ((show 0 ≤ (1-c.u*t)^2*(c.k+c.J)^3 by positivity).trans hx) (pow_pos hk _)
  apply lt_of_mul_lt_mul_right _ (mul_pos (pow_pos hk 4) (add_pos hk hb)).le
  calc
    _ = V*c.k^4*(c.k+b) := by ring
    _ ≤ V*(c.k+c.J*t)^4*(c.k+b) := by gcongr; exact le_add_of_nonneg_right (by positivity)
    _ < _ := hh
    _ = A*((1-c.u*t)^2*(c.k+c.J)^3)*c.k*(c.k+b*t)^2 := by
      unfold Chart.leftGain
      dsimp only [A,c]
      ring
    _ ≤ A*(X*c.k^3)*c.k*(Y*(c.k+b)) := by gcongr
    _ = _ := by dsimp only [A,c]; ring

private theorem damp {u t k j x L : ℝ}
    (hk : 0 < k) (hj : 0 < j) (hx : 0 ≤ x) (hl : 0 ≤ 1 - u * t)
    (h : j ≤ k * x) (hd : (1 - u * t) * (1 + x) ^ 2 ≤ L) :
    (1 - u * t) ^ 2 * (k + j) ^ 3 ≤ L ^ 2 * k ^ 3 := by
  calc
    _ ≤ (1-u*t)^2*(k*(1+x))^3 := by gcongr; linarith
    _ = (1-u*t)^2*(1+x)^3*k^3 := by ring
    _ ≤ (1-u*t)^2*(1+x)^4*k^3 := by gcongr <;> linarith
    _ = ((1-u*t)*(1+x)^2)^2*k^3 := by ring
    _ ≤ _ := by gcongr

variable (hw : M.chart.w ≤ 1 / 10)
include hw

theorem middle_excluded : 1 / 4 < M.chart.k := by
  let c := M.chart
  by_contra! hk
  have ht : (1:ℝ)/2 ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  have hu := c.u_pos
  have hp := c.k_pos
  have hb := c.w_pos
  have h₁ : c.J ≤ c.k*(0.2*c.u) := by
    rw [← c.uw,mul_comm,← mul_assoc]
    have h : c.w^2 ≤ c.k*0.2 := by
      dsimp only [c]
      linarith only [pow_le_pow_left₀ hb.le hw 2,M.away hw]
    exact mul_le_mul_of_nonneg_right h hu.le
  have h₂ : (1-c.u*(1/2))*(1+0.2*c.u)^2 ≤ 1 := by
    linarith only [hu,sq_nonneg c.u,pow_pos hu 3]
  have h₃ : (c.k+c.w*(1/2))^2 ≤ (c.k+c.w)*(c.k+c.w) := by
    rw [← pow_two]
    gcongr
    linarith
  have h := M.compressed ht hb (M.price_large ht le_rfl)
    (damp hp c.J_pos (by positivity) (by linarith only [M.u_one]) h₁ h₂) h₃
  have ha := M.small_alpha hw
  have ha' := c.α_pos
  have hs : (1-c.α*(1/2))^2 ≤ 1.01*(1-c.α) := by
    dsimp only [c] at *
    nlinarith only [ha,ha']
  have hy : c.k+c.w ≤ 0.47*(c.k+1/2) := by
    dsimp only [c]
    linarith only [hw,hk]
  have hh := mul_le_mul hs hy (add_pos hp hb).le
    (mul_pos (by norm_num) (sub_pos.mpr c.α_lt)).le
  have hpos := mul_pos (sub_pos.mpr c.α_lt) (show 0 < c.k+1/2 by positivity)
  dsimp only [c] at *
  linarith only [hh,h,hpos]

private theorem quarter {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1 / 10)
    (h : M.chart.Price M.chart.contact (1 / 4) b) : False := by
  let c := M.chart
  have ht : (1:ℝ)/4 ∈ Ico (0:ℝ) 1 := by constructor <;> norm_num
  have hu := c.u_pos
  have hp := c.k_pos
  have hk := (M.middle_excluded hw).le
  have h₁ : c.J ≤ c.k*(0.04*c.u) := by
    rw [← c.uw,mul_comm,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hu.le
    dsimp only [c]
    linarith only [pow_le_pow_left₀ c.w_pos.le hw 2,hk]
  have h₂ : (1-c.u*(1/4))*(1+0.04*c.u)^2 ≤ 0.949 := by
    dsimp only [c]
    linarith only [M.u_lower hw hk,sq_nonneg c.u,pow_pos hu 3]
  have h₃ : (c.k+b*(1/4))^2 ≤ c.k*(c.k+b) := by
    have hbk : b ≤ c.k := by dsimp only [c]; linarith
    nlinarith only [mul_le_mul_of_nonneg_left hbk hb.le,mul_pos hp hb]
  have hh := M.compressed ht hb h
    (damp hp c.J_pos (by positivity) (by linarith only [M.u_one]) h₁ h₂) h₃
  have hx : (1-c.α*(1/4))^2 ≤ 1 := by
    nlinarith only [c.α_pos,c.α_lt]
  have hy := mul_le_mul_of_nonneg_right hx hp.le
  have hz := mul_le_mul_of_nonneg_right (M.smaller_alpha hw hk).le
    (show 0 ≤ c.k+1/4 by positivity)
  have ht' := M.k_small hw hk
  dsimp only [c] at *
  linarith only [hh,hy,hz,ht']

omit hw in
/-- All models lie in the region w > 1/10. -/
theorem scale_lower : 1 / 10 < M.chart.w := by
  by_contra! hw
  rcases M.price_choice (t := 1/4) (by constructor <;> norm_num) with h | h
  · exact M.quarter hw (sq_pos_of_pos M.chart.w_pos)
      ((pow_le_of_le_one M.chart.w_pos.le M.chart.w_one.le (by decide)).trans hw) h
  · exact M.quarter hw M.chart.w_pos hw h

end
end SPR.N8.Infinity.Model
