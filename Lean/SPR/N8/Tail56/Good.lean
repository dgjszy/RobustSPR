import SPR.N8.Tail56.Meter
import SPR.N8.Five.Gain

/-!
# A multiplication rule allowing a negative coefficient on the value difference
-/

namespace SPR.N8.Tail56

open Polynomial

noncomputable section

namespace Meter

variable (T : Meter)

/-- Both bounds on the derivative at m are used when its sign is unknown. -/
def Good (f : ℝ → ℝ) :=
  0 < f T.m ∧ f T.m ≤ f T.p ∧ ∃ a b, HasDerivAt f a T.m ∧ HasDerivAt f b T.p ∧
    0 ≤ b ∧ T.c * T.gap * T.χ ^ 2 * max a 0 ≤ T.weight * (f T.p - f T.m) + T.gap * b

private theorem max_mul {a b f g u v : ℝ} (hf : 0 < f) (hg : 0 < g)
    (hu : f ≤ u) (hv : g ≤ v) : max (a * g + f * b) 0 ≤ max a 0 * v + u * max b 0 := by
  apply max_le
  · exact add_le_add (mul_le_mul (le_max_left _ _) hv hg.le (le_max_right _ _))
      (by
        rw [mul_comm f,mul_comm u]
        exact mul_le_mul (le_max_left _ _) hu hf.le (le_max_right _ _))
  · have := hf.trans_le hu
    have := hg.trans_le hv
    positivity

private theorem combine {a b c d f g u v w K k : ℝ}
    (hf : 0 < f) (hg : 0 < g) (hu : f ≤ u) (hv : g ≤ v) (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (h : K * max a 0 ≤ w * (u - f) + k * b)
    (i : K * max c 0 ≤ w * (v - g) + k * d) :
    K * max (a * g + f * c) 0 ≤ w * (u * v - f * g) + k * (b * v + u * d) := by
  have hh := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)
  rcases le_total 0 w with hw|hw
  · apply le_trans (mul_le_mul_of_nonneg_left (max_mul hf hg le_rfl le_rfl) hK)
    linarith only [mul_le_mul_of_nonneg_right h hg.le,mul_le_mul_of_nonneg_right i hf.le,
      mul_nonneg hw hh,mul_nonneg (mul_nonneg hk hb) (sub_nonneg.mpr hv),
      mul_nonneg (mul_nonneg hk hd) (sub_nonneg.mpr hu)]
  · apply le_trans (mul_le_mul_of_nonneg_left (max_mul hf hg hu hv) hK)
    linarith only [mul_le_mul_of_nonneg_right h (hg.trans_le hv).le,
      mul_le_mul_of_nonneg_right i (hf.trans_le hu).le,mul_nonpos_of_nonpos_of_nonneg hw hh]

theorem product {f g : ℝ → ℝ} (hc : 0 < T.c) (h : T.Good f) (i : T.Good g) :
    T.Good (fun t => f t * g t) := by
  obtain ⟨hf,hu,a,b,ha,hb,h₁,he⟩ := h
  obtain ⟨hg,hv,c,d,hd,hr,h₂,hi⟩ := i
  have := hg.trans_le hv
  have := hf.trans_le hu
  have := T.gp
  refine ⟨mul_pos hf hg,mul_le_mul hu hv hg.le (hf.trans_le hu).le,_,_,
    ha.mul hd,hb.mul hr,by positivity,?_⟩
  exact combine hf hg hu hv T.gp.le (by positivity) h₁ h₂ he hi

end Meter

end
end SPR.N8.Tail56
