import SPR.N5.Preliminaries.RootBands
import SPR.N5.Critical.StableExpansion
import SPR.N5.Definitions.General
import SPR.Common.QuadraticEnvelope

/-!
# One quintic numerator from the denominator root bands

Two nested quadratic envelopes bound the even part strictly. For the odd part
the same quadratic multiplier leaves a square at one extreme and a square
times a positive quadratic at the other. Their sum certifies every frequency.
-/

namespace SPR.N5.Direct
noncomputable section

/-- The six descending coefficients with even part
`(C-B) * (k*t*(t-c) + m*(t-B)*(t-b))` and odd part
`k*m*((t-b)*(t-c) - (C-B)*(t-B))`. -/
def bandNumerator (B b c C k m : ℝ) : Vec6 :=
  ![k * m, (C - B) * (k + m), k * m * (b + c + (C - B)), (C - B) * (k * c + m * (B + b)),
    k * m * (b * c + (C - B) * B), (C - B) * m * B * b]

/-- Both odd extremes support one nonnegative residual, including their roots. -/
theorem odd_band_residual {B b c C t O : ℝ} (hBb : B < b) (hbc : b < c)
    (hsum : b + c ≤ B + C) (hlo : (t - B) * (t - C) ≤ O) (hhi : O ≤ (t - b) * (t - c)) :
    0 ≤ (C - B) * (t - c) * ((t - B) * (t - b)) +
      ((t - b) * (t - c) - (C - B) * (t - B)) * O := by
  let H := (t - b) * (t - c) - (C - B) * (t - B)
  let J := (t - b) * (t - c) - (C - B) * (t - C)
  have hJ : 0 ≤ J := by
    have h := mul_nonneg (sub_nonneg.mpr hsum)
      (show 0 ≤ 3 * (C - B) + (b - B) + (c - B) by linarith)
    have hp := mul_nonneg (sub_nonneg.mpr hBb.le) (sub_nonneg.mpr (hBb.trans hbc).le)
    dsimp [J]
    nlinarith only [h, hp, sq_nonneg (2 * (t - B) - ((C - B) + (b - B) + (c - B)))]
  change 0 ≤ (C - B) * (t - c) * ((t - B) * (t - b)) + H * O
  by_cases hH : 0 ≤ H
  · have hid : (C - B) * (t - c) * ((t - B) * (t - b)) + H * ((t - B) * (t - C)) =
        (t - B) ^ 2 * J := by
      dsimp [H, J]
      ring
    linarith only [hid, mul_nonneg (sq_nonneg (t - B)) hJ, mul_le_mul_of_nonneg_left hlo hH]
  · have hid : (C - B) * (t - c) * ((t - B) * (t - b)) + H * ((t - b) * (t - c)) =
        ((t - b) * (t - c)) ^ 2 := by
      dsimp [H]
      ring
    linarith only [hid, sq_nonneg ((t - b) * (t - c)),
      mul_le_mul_of_nonpos_left hhi (le_of_not_ge hH)]

/-- The odd root sums recover the width of the quadratic coefficient. -/
private theorem odd_root_sums {K : Box5} (R : RootBands K) : R.oU + R.pL ≤ R.oL + R.pU := by
  have h₀ := R.odd_lower 0
  have h₁ := R.odd_lower 1
  have u₀ := R.odd_upper 0
  have u₁ := R.odd_upper 1
  unfold Box5.oddLower at h₀ h₁
  unfold Box5.oddUpper at u₀ u₁
  nlinarith only [h₀, h₁, u₀, u₁, K.h2]

/-- Substitute the strict even envelope in the pairing. Strictness comes from
the product of the two envelope gaps at every nonnegative squared frequency. -/
private theorem band_pairing_pos {a : Poly5} {B b c C k m t : ℝ}
    (hz : B < C) (hk : 0 < k) (hm : 0 < m) (ht : 0 ≤ t)
    (hl : k * (t * (t - c)) < evenPart a t) (hu : evenPart a t < m * ((t - B) * (t - b)))
    (hres : 0 ≤ (C - B) * (t - c) * ((t - B) * (t - b)) +
      ((t - b) * (t - c) - (C - B) * (t - B)) * oddPart a t) :
    0 < generalPairing a (bandNumerator B b c C k m) t := by
  let E := evenPart a t
  have hgap := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)
  have he := mul_pos (sub_pos.mpr hz) (add_pos_of_nonneg_of_pos (sq_nonneg E) hgap)
  have ho := mul_nonneg (mul_nonneg (mul_pos hk hm).le ht) hres
  apply lt_of_lt_of_eq (add_pos_of_pos_of_nonneg he ho)
  simp [E, generalPairing, bandNumerator, numeratorEven, numeratorOdd]
  ring

/-- The two even scale factors and all six numerator coefficients depend only on the box. -/
theorem RootBands.synthesis {K : Box5} (R : RootBands K) (hK : K.RobustlyHurwitz) :
    ∃ n : Polynomial ℝ, n.natDegree = 5 ∧ ∀ a, K.Contains a → FrequencySPR a.toPoly n := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := R.ordered
  have hc : 0 < R.pL := by linarith
  have hwidth : 0 < R.fL - R.eU := by linarith
  have ha : 0 < K.lower.a1 := (quintic_coefficients_pos (hK _ (K.corner_mem .C))).1
  have hd : 0 < K.upper.a1 := ha.trans_le K.h1
  let k := K.lower.a1 * ((R.fU - R.eL) / R.pL)
  let m := K.upper.a1 * ((R.fL - R.eU) / (R.oU - R.oL))
  have hk : 0 < k := mul_pos ha (div_pos (by linarith) hc)
  have hm : 0 < m := mul_pos hd (div_pos hwidth (sub_pos.mpr h₄))
  let v := bandNumerator R.oL R.oU R.pL R.pU k m
  refine ⟨numeratorPoly v, numeratorPoly_degree v (ne_of_gt (mul_pos hk hm)), ?_⟩
  intro a haK
  apply (general_frequencySPR_iff (hK a haK) v).mpr
  intro t ht
  obtain ⟨hel, heu, hol, hou⟩ := K.component_bounds haK ht
  rw [R.even_lower] at hel
  rw [R.even_upper] at heu
  rw [R.odd_lower] at hol
  rw [R.odd_upper] at hou
  apply band_pairing_pos (by linarith) hk hm ht
  · have hn := SPR.nested_quadratics h₁ (show R.eL < R.fU by linarith) h₇ t
    simp only [sub_zero] at hn
    refine lt_of_lt_of_le ?_ hel
    dsimp [k]
    linear_combination K.lower.a1 * hn
  · have hn := SPR.nested_quadratics h₃ h₄ h₅ t
    have h := mul_lt_mul_of_pos_left hn hm
    have hid : m * ((R.oU - R.oL) / (R.fL - R.eU)) = K.upper.a1 := by
      dsimp [m]
      field_simp [ne_of_gt (sub_pos.mpr h₄), ne_of_gt hwidth]
    apply heu.trans_lt
    calc
      _ = m * ((R.oU - R.oL) / (R.fL - R.eU) * (t - R.eU) * (t - R.fL)) := by
        rw [← hid]
        ring
      _ < _ := h
  · exact odd_band_residual h₄ (by linarith) (odd_root_sums R) hol hou

/-- Stable expansion supplies strict root bands even when some original widths vanish. -/
theorem synthesis_from_root_bands : RobustSPRStatement := by
  intro K hK
  obtain ⟨ε, hε, hL, hw⟩ := K.exists_stable_fullWidth_expansion hK
  obtain ⟨R⟩ := (K.expand ε hε.le).rootBands hL hw
  obtain ⟨n, hn, hpos⟩ := R.synthesis hL
  exact ⟨n, hn, fun a ha => hpos a (K.expand_subset hε.le ha)⟩

end
end SPR.N5.Direct
