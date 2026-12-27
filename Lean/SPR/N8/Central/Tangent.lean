import SPR.N8.Central.Loss
import SPR.N8.Head.Factor

/-!
# The first two tangencies with a single right pole

Read the same value and derivative from the two sheets of the spectrum.
The loss term is the negative logarithmic derivative of Z.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open Middle Early Set Filter

variable {p S P E : ℝ[X]} {r s h l u v t n : ℝ}

def outer (v h l n t : ℝ) := gap v t - gap h t + (gap v t-gap l t) + gap n t

theorem Z_pos (h : 0 < p.coeff 4) (hr : r < t) (hn : t < n) (he : 0 < p.eval t) :
    0 < Z p r n t :=
  div_pos (div_pos he h) (mul_pos (sub_pos.mpr hr) (sub_pos.mpr hn))

theorem negSlope_eq (hd : p.natDegree ≤ 4) (hp : 0 < p.coeff 4)
    (hr : r < t) (hn : t < n) (he : 0 < p.eval t) :
    negSlope p r n t = 1 / (t - r) - slope p t - gap n t := by
  have h₁ := sub_pos.mpr hr
  have h₂ := sub_pos.mpr hn
  have ht := hasDerivAt_id' t
  have H := ((p.hasDerivAt t).div_const (p.coeff 4)).div
    ((ht.sub_const r).mul (ht.const_sub n)) (mul_pos h₁ h₂).ne'
  have h₃ := (deriv_Z hd hp hr hn).unique H
  simp only [Pi.mul_apply] at h₃
  rw [negSlope,h₃,Z,J,Middle.slope,gap]
  field_simp
  ring

theorem tangent (hp : Four P r s h l) (he : Width E) (hl : Head.Split S p u v)
    (hc : 0 < p.coeff 4) (ht : 0 < t) (hr : r < t) (hs : t < s)
    (hu : t < u) (hv : t < v) (hn : t < n)
    (hf : P.eval t < 0) (hz : S.eval t + P.eval t * E.eval t = 0)
    (hpos : ∀ z, 0 < z → 0 ≤ S.eval z + P.eval z * E.eval z) :
    gap s t = 2 * gap u t + outer v h l n t + negSlope p r n t + slope E t := by
  have h₁ := he.pos _ ht
  have h₂ := mul_neg_of_neg_of_pos hf h₁
  have h₃ : 0 < S.eval t := by linarith only [hz,h₂]
  have h₄ : 0 < p.eval t := by
    rw [hl.factor] at h₃
    exact pos_of_mul_pos_left (pos_of_mul_pos_left h₃ (sq_nonneg _)) (sq_nonneg _)
  have hp' : P ≠ 0 := by intro h; simp [h] at hf
  have h₅ := hs.trans hp.sh
  have h₆ := h₅.trans hp.hk
  have hd₀ : HasDerivAt (fun _ : ℝ ↦ P.leadingCoeff) (P.leadingCoeff * 0) t := by
    rw [mul_zero]
    exact hasDerivAt_const _ _
  have hd₁ := normalized_deriv_mul hd₀ (normalized_deriv_gap t r (sub_ne_zero.mpr hr.ne))
  have hd₂ := normalized_deriv_mul hd₁ (normalized_deriv_gap t s (sub_pos.mpr hs).ne')
  have hd₃ := normalized_deriv_mul hd₂ (normalized_deriv_gap t h (sub_pos.mpr h₅).ne')
  have hd₄ := normalized_deriv_mul hd₃ (normalized_deriv_gap t l (sub_pos.mpr h₆).ne')
  have hd := normalized_deriv_mul hd₄ (poly_deriv h₁)
  have hl₁ := normalized_deriv_mul (poly_deriv h₄)
    (normalized_deriv_gap_sq t v (sub_pos.mpr hv).ne')
  have hl₂ := normalized_deriv_mul hl₁ (normalized_deriv_gap_sq t u (sub_pos.mpr hu).ne')
  have hm : IsLocalMin (fun z ↦ S.eval z + P.eval z * E.eval z) t := by
    filter_upwards [Ioi_mem_nhds ht] with z hz'
    rw [hz]
    exact hpos z hz'
  simp_rw [hl.factor,hp.factor hp'] at hm
  have hq := hm.hasDerivAt_eq_zero (hl₂.add hd)
  rw [← hl.factor,← hp.factor hp',eq_neg_of_add_eq_zero_right hz] at hq
  rw [negSlope_eq hl.degree hc hr hn h₄]
  apply mul_left_cancel₀ h₃.ne'
  unfold outer gap
  rw [show -1 / (r-t) = 1 / (t-r) by rw [← neg_sub t r,div_neg,neg_div,neg_neg]] at hq
  simp only [div_eq_mul_inv] at hq ⊢
  linarith only [hq]

end
end SPR.N8.Central
