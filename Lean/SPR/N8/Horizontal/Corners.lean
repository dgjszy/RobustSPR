import SPR.N8.Horizontal.Cap

/-!
# Bounding the height quotient by four corner values

The quotient increases with k. At fixed k it is convex separately
in height and in location. The proof only needs interval sublevels.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


theorem mono_cap {k K h l : ℝ} (hk : 0 < k) (hk' : k ≤ K)
    (hh : 0 ≤ h) (ht : h ≤ 1) (hl : 0 ≤ l) (hu : l ≤ 1) :
    cap k h l ≤ cap K h l := by
  have hp := hk.trans_le hk'
  have hm {v : ℝ} (hv : 0 ≤ v) (he : h*l ≤ v) :
      (k+h*l)/(k+v) ≤ (K+h*l)/(K+v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr he)]
  unfold cap
  rw [sq,sq,mul_div_mul_comm,mul_div_mul_comm]
  exact mul_le_mul (hm hh (mul_le_of_le_one_right hh hu)) (hm hl
    (mul_le_of_le_one_left hl ht)) (by positivity) (by positivity)

theorem span_cap {k h a b l C : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (ha : 0 ≤ a)
    (hl : a ≤ l) (hu : l ≤ b) (h₁ : cap k h a ≤ C) (h₂ : cap k h b ≤ C) :
    cap k h l ≤ C := by
  rcases hl.eq_or_lt with he|he
  · rwa [← he]
  have hp := ha.trans hl
  have hq := hp.trans hu
  unfold cap at *
  rw [div_le_iff₀ (by positivity)] at h₁ h₂ ⊢
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (he.trans_le hu))
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hu
  linarith only [mul_le_mul_of_nonneg_left h₁ hy,mul_le_mul_of_nonneg_left h₂ hx,
    mul_nonneg (mul_nonneg hx hy) (mul_nonneg (sub_nonneg.mpr (hl.trans hu)) (sq_nonneg h))]

theorem cap_comm (k h l : ℝ) : cap k h l = cap k l h := by
  unfold cap
  rw [mul_comm h,mul_comm (k+h)]

theorem corners {k K h l a b c d V : ℝ} (hk : 0 < k) (hk' : k ≤ K)
    (ha : 0 ≤ a) (ha' : a ≤ h) (hb : h ≤ b) (ht : h ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ l) (hd : l ≤ d) (hu : l ≤ 1)
    (h₁ : cap K a c ≤ V) (h₂ : cap K b c ≤ V)
    (h₃ : cap K a d ≤ V) (h₄ : cap K b d ≤ V) :
    cap k h l ≤ V := by
  have hp := hk.trans_le hk'
  have hh := ha.trans ha'
  refine (mono_cap hk hk' hh ht (hc.trans hc') hu).trans (span_cap hp hh hc hc' hd ?_ ?_)
  · rw [cap_comm]
    exact span_cap hp hc ha ha' hb ((cap_comm _ _ _).le.trans h₁) ((cap_comm _ _ _).le.trans h₂)
  · rw [cap_comm]
    exact span_cap hp (hc.trans (hc'.trans hd)) ha ha' hb
      ((cap_comm _ _ _).le.trans h₃) ((cap_comm _ _ _).le.trans h₄)

end
end SPR.N8.Horizontal
