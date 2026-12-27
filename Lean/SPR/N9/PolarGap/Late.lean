import SPR.N9.PolarGap.Radius
import SPR.N9.PolarGap.Width

/-!
# Anchored growth after the small-gap interval

It suffices here to pay twice the current value. The omitted
contributions of the first site are strictly positive.
-/
namespace SPR.N9.PolarGap
noncomputable section
open Jet Polynomial

variable {p q t a j R m : ℝ} {W : ℝ[X]}

theorem payable (ht : a < t) (htm : t ≤ m) (hm : m < j) (hj : j < p) (hp : p < q)
    (hs : j - t ≤ R) (h₃ : 3 * R ≤ j - a)
    (h₄ : R * (j - a + (j - m)) ≤ (j - m) * (3 * (j - a) - 5 * (j - m)))
    (hu : (p - j) * (q - j) ≤ R ^ 2) :
    2 * (j - t) ≤ (t - a) * (2 * (j - t) * (inv p t + inv q t) - 1) := by
  have hd := sub_pos.mpr (htm.trans_lt hm)
  have hr := hd.trans_le hs
  have hv := means (sub_pos.mpr hj) (sub_pos.mpr (hj.trans hp)) hd hs hu
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at hv
  have h : 2 ≤ (R+(j-t))*(inv p t+inv q t) := by
    have l : 0 < R+(j-t) := add_pos hr hd
    rw [mul_comm]
    simpa only [inv,sub_zero] using (div_le_iff₀ l).mp hv
  have e := between (sub_le_sub_left htm j) hs h₃ h₄ hr
  apply le_of_mul_le_mul_left _ (add_pos hr hd)
  linarith only [e,mul_le_mul_of_nonneg_left h (mul_pos (sub_pos.mpr ht) hd).le]

theorem pay
    (h : 2 * (j - t) ≤ (t - a) * (2 * (j - t) * (inv p t + inv q t) - 1)) :
    2 * (cost j p q).v t ≤ (t - a) * (cost j p q).d t := by
  have v := mul_nonneg (sq_nonneg (inv p t)) (sq_nonneg (inv q t))
  simp only [cost,times,fall,double]
  linarith only [mul_le_mul_of_nonneg_right h v]

theorem pay_width (ha : 0 < a) (ht : a < t) (htj : t < j) (hj : j < p) (hp : p < q)
    (hw : ∀ i, 0 ≤ W.coeff i) (hw' : ∀ t, 0 < t → 0 < W.eval t)
    (hu : (p - j) * (q - j) ≤ (j - a) ^ 2)
    (h : 2 * (cost j p q).v t ≤ (t - a) * (cost j p q).d t) :
    0 < growth a (bill W j p q).v (bill W j p q).d t := by
  obtain ⟨v,d,_,_⟩ := short (le_refl a) (ht.trans htj) hj hp hu
  have hv : 0 < (cost j p q).v t := by
    have e₁ : 0 < inv p t := one_div_pos.mpr (sub_pos.mpr (htj.trans hj))
    have e₂ : 0 < inv q t := one_div_pos.mpr (sub_pos.mpr (htj.trans (hj.trans hp)))
    have e := sub_pos.mpr htj
    simp only [cost,times,fall,double]
    positivity
  have da := sub_pos.mpr ht
  have hd := mul_nonneg (amount (nonnegStep hw) ha) v.le
  have dh := mul_nonneg (amount (nonnegStep hw) (ha.trans ht)) hv.le
  have hl := mul_pos (hw' a ha) d
  have hf := mul_pos (hw' a ha) v
  apply div_pos _ (pow_pos da 3)
  simp only [excess,bill,times,poly]
  linarith only [hf,mul_pos da hl,mul_nonneg da.le hd,mul_nonneg da.le dh,
    mul_le_mul_of_nonneg_left h (hw' t (ha.trans ht)).le]

end
end SPR.N9.PolarGap
