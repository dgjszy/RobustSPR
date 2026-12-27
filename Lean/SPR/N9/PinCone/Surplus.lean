import SPR.N9.PinCone.Early

/-!
# The last coefficient of the cubic interpolant

For a point past both early nodes the first three Newton terms
are strictly positive. Keep the fourth one and the remainder exactly.
-/
namespace SPR.N9.PinCone
open Polynomial Set
noncomputable section

variable {w v p h : ℝ} {f a b g u r : ℝ → ℝ} {P : ℝ[X]}

def third (w v t : ℝ) := (t-w)^2 * (t-v)

theorem excess (hf : 0 < f w) (ha : 0 < a w) (hb : 0 < b v)
    (ea : Step 0 p w f a) (eb : Step 0 p w a b) (eu : Step 0 p v b u)
    (er : Step 0 p v u r) (hwv : w < v)
    {t : ℝ} (ht : t ∈ Ioo 0 p) (hv : v < t) :
    third w v t * u v + ((t - w) * (t - v))^2 * r t < f t := by
  have hx := sub_pos.mpr (hwv.trans hv)
  have h₁ := mul_pos hx ha
  have h₂ := mul_pos (sq_pos_of_pos hx) hb
  rw [ea t ht,eb t ht,eu t ht,er t ht]
  unfold third
  linarith only [hf,h₁,h₂]

/-- A single positive coefficient is bounded above at every right point
and bounds the original quartic from above beyond h. -/
theorem common (hd : P.natDegree ≤ 4)
    (hf : 0 < f w) (ha : ContinuousOn a (Ioo 0 p)) (ha' : 0 < a w)
    (hb : Strong 0 p b) (ea : Step 0 p w f a) (eb : Step 0 p w a b)
    (hg : ContinuousOn g (Ioo 0 p)) (hw : w ∈ Ioo 0 p) (hv : v ∈ Ioo 0 p)
    (hwv : w < v)
    (he : ∀ t ∈ Ioo 0 p, P.eval t = (h - t) * f t + ((t - w) * (t - v)) ^ 2 * g t) :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Ioo v p, third w v t * e < f t ∧
      (h < t → P.eval t < P.coeff 4 * ((t - w) * (t - v)) ^ 2 +
        (h - v) * third w v t * e) := by
  obtain ⟨u,r,hu,hr,eu,er,eg⟩ := expand_steps hd ha hb ea eb hg hw hv he
  refine ⟨u v,hu.pos hv,?_⟩
  intro t ht
  have ht₀ : t ∈ Ioo 0 p := ⟨hv.1.trans ht.1,ht.2⟩
  have hs := excess hf ha' (hb.pos hv) ea eb eu er hwv ht₀ ht.1
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hr.pos ht₀).le)).trans_lt hs
  intro hht
  rw [he t ht₀,eg t ht₀]
  have e := mul_lt_mul_of_pos_left hs (sub_pos.mpr hht)
  unfold third at e ⊢
  linear_combination e

end
end SPR.N9.PinCone
