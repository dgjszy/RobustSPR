import SPR.N9.Chord9.Slope

/-!
# The two low chords and the high chord

The fifth price exceeds the price on an actual minimizing row. We use
only this strict comparison for the chord inequality.
-/

noncomputable section
namespace SPR.N9.Chord9
open Secant

variable {x y a b k : ℝ}

theorem pair_good (hy : 0 < y) (ha : 0 < a) (hk : a < k) (hb : k < b)
    (ht : b * y < 1) : Good y (rate y (pair a b k y)) := by
  have h₁ := mul_lt_mul_of_pos_right hk hy
  have h₂ := mul_lt_mul_of_pos_right hb hy
  have hd := sub_pos.mpr (h₂.trans ht)
  have hn := sub_pos.mpr ht
  apply rate_good hy (div_pos (mul_pos (sub_pos.mpr (h₁.trans (h₂.trans ht))) hn) hd)
  rw [div_lt_one hd]
  exact (mul_lt_of_lt_one_left hn (sub_lt_self _ (mul_pos ha hy))).trans
    (sub_lt_sub_left h₂ 1)

theorem concave (hx : 0 < x) (h : x < y) (hk : k * x < 1) (hl : k * y < 1)
    (ha : a < k) (hb : k < b) : 1 < cut x y (pair a b k x) (pair a b k y) := by
  rw [← sub_neg,pair_cut h hk hl]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos hx (hx.trans h)) (sub_pos.mpr ha))
      (sub_neg.mpr hb)) (mul_pos (sub_pos.mpr hk) (sub_pos.mpr hl))

/-- The high chord beats the combined low slopes. No absolute gain occurs. -/
theorem chords {A B U V X Y : ℝ} (hx : 0 < x) (h : x < y)
    (hg : Good y (rate y U)) (hj : Good y (rate y V))
    (hc : 1 < cut x y A U) (hd : 1 < cut x y B V)
    (he : cut x y X Y < 1) (hp : 0 < Y) (ht : Y * (A * B) < X * (U * V)) :
    mix x y (rate y U) (rate y V) < rate y Y := by
  have hy := hx.trans h
  have h₁ := low_interior hx h hc
  have h₂ := low_interior hx h hd
  have h₃ := high_interior hx h he
  have h₄ := hg.right
  have h₅ := hj.right
  rw [rate_eq hy] at h₄ h₅
  apply mix_lt hx h hg hj
  rw [rate_eq hy,rate_eq hy,rate_eq hy]
  exact (mul_lt_mul_of_pos_left (mul_lt_mul h₁ h₂.le (hj.before h)
    ((hg.before h).trans h₁).le) hp).trans
    (ht.trans (mul_lt_mul_of_pos_right h₃ (mul_pos h₄ h₅)))

/-- A root bound with the exact positive correction from the low slopes. -/
theorem price {m : ℝ} (hy : 0 < y) (hk : k * y < 1)
    (ht : m < rate y (pair a b k y)) :
    k + (1 - k * y) * m < a + b - a * b * y := by
  have hd := sub_pos.mpr hk
  rw [rate,lt_div_iff₀ hy,lt_sub_iff_add_lt,pair,add_comm (m * y),div_add' _ _ _ hd.ne',
    div_lt_iff₀ hd] at ht
  apply lt_of_mul_lt_mul_left _ hy.le
  linarith only [ht]

end SPR.N9.Chord9
end
