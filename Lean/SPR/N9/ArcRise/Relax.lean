import SPR.N9.ArcRise.Ratio
import SPR.N9.ArcPair.Both

/-!
# Enlarging the translated offset and reducing the true third gap
-/
namespace SPR.N9.ArcRise
noncomputable section
open ArcPair
variable {Z J J' H G M x y : ℝ}

/-- The old comparison implies that the new obstruction is increasing in J. -/
theorem relax (h : Readings Z H G x y) (hj : 0 < J) (he : 0 < bill Z J H G x y)
    (hj' : J ≤ J') (hg : M ≤ G) : 0 < bill Z J' H M x y := by
  have hx := h.left
  have hy := hx.trans h.step
  have hz := hy.trans h.end_lt
  have hh := h.first_pos
  have ha := h.second_pos
  have hp := mul_pos hx hy
  have ht := mul_pos (sub_pos.mpr h.rise) hp
  rw [first hx hy] at ht
  have hv := pos_of_mul_pos_right ht (sub_pos.mpr h.step).le
  have h₁ := mul_nonneg (sub_nonneg.mpr hj') hv.le
  have hb : H < Z := by
    have hf := pos_of_mul_pos_left
      (lt_of_lt_of_le (mul_pos (mul_pos hz hh) ha) (sub_pos.mp hv).le) hp.le
    linarith only [hf, ha, hx, hy]
  have hu : 0 < Z - H + J' := add_pos (sub_pos.mpr hb) (hj.trans_le hj')
  have hs : 0 < J' + x + y := add_pos (add_pos (hj.trans_le hj') hx) hy
  have h₂ := mul_nonneg (sub_nonneg.mpr hg)
    (add_pos (mul_pos hu hp) (mul_pos (mul_pos hz hh) hs)).le
  unfold bill at he ⊢
  linarith only [he, h₁, h₂]

/-- Strict loss of a positive interval at the left of the last cubic root. -/
theorem interval (h : Readings Z H G x y) (hj : 0 < J) (he : 0 < bill Z J H M x y)
    (hm : 0 < M) (hg : M ≤ G) :
    0 < (J - H - M) * (x * y) - H * M * (J + x + y) := by
  have hx := h.left
  have hy := hx.trans h.step
  have hz := hy.trans h.end_lt
  have hh := h.first_pos
  have hp : H * M < x * y := by
    linarith only [mul_pos hh hm, mul_le_mul_of_nonneg_left hg hh.le, h.products.1]
  have ht : 0 < J * (H + M + x + y) + x * y - H * M := by
    rw [add_sub_assoc]
    exact add_pos (by positivity) (sub_pos.mpr hp)
  exact pos_of_mul_pos_right ((mul_pos (mul_pos hx hy) ht).trans (sub_pos.mp he)) hz.le

end
end SPR.N9.ArcRise
