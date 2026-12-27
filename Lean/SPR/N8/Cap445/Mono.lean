import SPR.N8.Cap445.Functions

/-!
# Monotonicity in the product and the length parameter
-/

namespace SPR.N8.Cap445

noncomputable section

/-- Side conditions at the numerator, including a possible coincident pair. -/
structure Box (z s t d l : ℝ) : Prop where
  zp : 0 ≤ z
  z1 : z < 1
  sp : 0 ≤ s
  tp : 0 ≤ t
  ts : t ≤ s ^ 2
  dp : 0 ≤ d
  ds : d ≤ s
  lp : 0 < l
  l1 : l ≤ 1

namespace Box

variable {z s t d l : ℝ} (h : Box z s t d l)
include h

theorem gp : 0 < G s d := by unfold G; linarith only [h.ds, h.sp]
theorem bp : 0 < base s t z := by
  have ht := h.tp
  have hs := h.sp
  have hz := h.zp
  unfold base
  positivity
theorem pp : 0 < pair s t l :=
  add_pos_of_nonneg_of_pos (add_nonneg h.tp
    (mul_nonneg (mul_nonneg (by norm_num) h.sp) h.lp.le)) (sq_pos_of_pos h.lp)

theorem prod_mono {u : ℝ} (ht : t ≤ u) : pair s t l / base s t z ≤
    pair s u l / base s u z := by
  have hu : 0 < base s u z := by
    unfold base
    have hu := h.tp.trans ht
    have hs := h.sp
    have hz := h.zp
    positivity
  have hl := sub_pos.mpr ((mul_le_of_le_one_left h.zp h.l1).trans_lt h.z1)
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg h.lp.le h.zp)
  have he := mul_nonneg (sub_nonneg.mpr ht)
    (mul_nonneg hl.le (add_nonneg hp.le (mul_nonneg (mul_nonneg
      (by norm_num : (0:ℝ) ≤ 2) h.sp) h.zp)))
  rw [div_le_div_iff₀ h.bp hu]
  unfold pair base
  linarith only [he]

theorem length_mono {m : ℝ} (hl : l ≤ m) :
    pair s t l / (G s d + l) ≤ pair s t m / (G s d + m) := by
  have hp := h.lp.trans_le hl
  have hg := h.gp
  have hs : s ≤ G s d := by unfold G; linarith only [h.ds, h.sp]
  have hv : 0 ≤ 2 * s * G s d - t := by
    linarith only [h.ts, mul_nonneg h.sp (sub_nonneg.mpr hs), sq_nonneg s]
  have hh := mul_nonneg (sub_nonneg.mpr hl) (add_nonneg hv
    (add_nonneg (mul_pos hg (add_pos h.lp hp)).le (mul_pos h.lp hp).le))
  rw [div_le_div_iff₀ (add_pos hg h.lp) (add_pos hg hp)]
  unfold pair
  linarith only [hh]

end Box

end
end SPR.N8.Cap445
