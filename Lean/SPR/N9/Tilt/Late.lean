import SPR.N9.Tilt.Chord

/-!
# A repeated terminal pole and the chord in the interior
-/

namespace SPR.N9.Tilt

open Polynomial SPR.N8.Twin

noncomputable section



variable {a b c d t x y : ℝ} {B : Pair}

def late (B : Pair) (y t : ℝ) := B.val t / (y-t)^2

theorem late_slope (B : Pair) (hx : a < x) (hy : x < y) :
    slope (late B y) a x =
    (2 * phi B y a / (y-x) + (x-a) * B.val y / (y-x)^2) / (y-a)^2 := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr hy
  have h₃ := sub_pos.mpr (hx.trans hy)
  unfold slope late phi Pair.val quad
  field_simp
  ring

theorem late_rising (ha : 0 < a) (hy : a < y) (hf : 0 ≤ phi B y a) :
    Rising (late B y) a y := by
  have hp := B.nn (ha.trans hy).le
  refine ⟨div_nonneg (B.nn ha.le) (sq_nonneg _),?_,?_⟩
  · intro x hx ht
    have := sub_pos.mpr hx
    have := sub_pos.mpr ht
    rw [late_slope B hx ht]
    positivity
  intro x t hx ht ht'
  rw [late_slope B hx (ht.trans ht'),late_slope B (hx.trans ht) ht']
  have := sub_pos.mpr hx
  have := sub_pos.mpr ht'
  have := sub_pos.mpr (ht.trans ht')
  have := sub_pos.mpr (hx.trans ht)
  gcongr

theorem late_strict (ha : 0 < a) (hc : a < c) (hd : c < d) (hy : d < y)
    (hf : 0 ≤ phi B y a) (hb : 0 < B.val y) : late B y c < late B y d := by
  have h := late_rising ha (hc.trans (hd.trans hy)) hf
  have he := h.mono c d hc hd hy
  have hs : 0 < slope (late B y) a c := by
    rw [late_slope B hc (hd.trans hy)]
    have h₁ := sub_pos.mpr hc
    have h₂ := sub_pos.mpr (hd.trans hy)
    have h₃ := sub_pos.mpr (hc.trans (hd.trans hy))
    exact div_pos (add_pos_of_nonneg_of_pos (by positivity) (by positivity)) (by positivity)
  rw [Rising.read (late B y) hc,Rising.read (late B y) (hc.trans hd)]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right hd a) hs |>.trans_le
    (mul_le_mul_of_nonneg_left he (sub_pos.mpr (hc.trans hd)).le)) _

theorem late_center (ha : 0 < a) (hc : a < c) (hd : c < d) (hy : d < y)
    (hf : phi B y a < 0) (he : (y - c) ^ 2 ≤ B.val c) : late B y c < late B y d := by
  have h₁ := sub_pos.mpr hy
  have h₂ := sub_pos.mpr (hd.trans hy)
  have h₃ := sub_pos.mpr hd
  have h₄ := (between ha (hc.trans (hd.trans hy)) hf).2
  have h₅ : 0 < phi B y c := by
    unfold phi
    linarith only [he,mul_pos h₂ (sub_pos.mpr h₄)]
  have h₆ := B.nn (ha.trans (hc.trans (hd.trans hy))).le
  rw [Rising.read (late B y) hd,late_slope B hd hy]
  exact lt_add_of_pos_right _ (mul_pos h₃ (div_pos
    (add_pos_of_pos_of_nonneg (by positivity) (by positivity)) (by positivity)))

/-- The transformed real part of the second quadratic cannot cross the first pole. -/
theorem disk_bound (ha : 0 < a) (hb : a < b) (hc : b < c) (hd : c < d) (hy : d < y)
    (hw : c - b < y - c) (he : phi B y a < 0 → (y - c) ^ 2 ≤ B.val c) :
    0 ≤ (B.m - b) * (B.m - d) + B.p - B.m^2 := by
  by_contra! ht
  have h₁ : b < B.m := by
    by_contra! h
    have h₃ := B.nn (ha.trans hb).le
    unfold Pair.val quad at h₃
    linarith only [h₃,ht,mul_nonneg (sub_nonneg.mpr h) (sub_pos.mpr (hc.trans hd)).le]
  have h₂ : B.m < d := by
    by_contra! h
    linarith only [ht,B.bound (ha.trans (hb.trans h₁)).le,
      mul_nonneg (sub_pos.mpr h₁).le (sub_nonneg.mpr h)]
  have hf : phi B y a < 0 := by
    unfold phi Pair.val quad
    linarith only [ht,mul_pos (sub_pos.mpr hb) (sub_pos.mpr (h₂.trans hy)),
      mul_pos (sub_pos.mpr h₁) (sub_pos.mpr hy)]
  have h₃ := he hf
  unfold Pair.val quad at h₃
  have hv := pow_lt_pow_left₀ hw (sub_pos.mpr hc).le (by decide : 2 ≠ 0)
  have hu := pow_lt_pow_left₀ (sub_lt_sub_right hy c) (sub_pos.mpr hd).le (by decide : 2 ≠ 0)
  linarith only [mul_lt_mul_of_pos_left ht (sub_pos.mpr (hc.trans hd)),
    mul_lt_mul_of_pos_left hv (sub_pos.mpr h₂),mul_lt_mul_of_pos_left hu (sub_pos.mpr h₁),
    mul_le_mul_of_nonneg_left h₃ (sub_pos.mpr (hc.trans hd)).le]

end
end SPR.N9.Tilt

