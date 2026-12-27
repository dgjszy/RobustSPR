import SPR.N9.SingleEnclosure.Domain

/-!
# Two uses of the third contact

Decreasing q makes the chord comparison easier, even though q is
present on both sides. Completing the square in √q gives an upper
bound, while holding q fixed gives a bound on σ(1−η).
-/

noncomputable section
namespace SPR.N9.SingleEnclosure
open SingleScale

variable {t : Layout}

/-- Move the chord to smaller q and s before eliminating b. -/
theorem relaxed (h : Laws t) {q g : ℝ} (hq : 0 ≤ q)
    (hl : q ≤ t.q) (hg : g ≤ t.s) :
    t.σ * (1 - t.η) * (1 - q) < (1 - t.b) * (1 - g * q / t.b) := by
  have hr := mul_lt_mul_of_pos_right h.chord (sub_pos.mpr (hl.trans_lt t.q1))
  have hn : (1 - t.s * t.q / t.b) * (1 - q) ≤ (1 - g * q / t.b) * (1 - t.q) := by
    have hm := mul_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr t.bs).le
    have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr hg) hq) (sub_pos.mpr t.q1).le
    have hb := t.bp
    field_simp
    linarith only [hm,he]
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr t.q1)).mp
  linarith only [hr,mul_le_mul_of_nonneg_left hn (sub_pos.mpr t.bw).le]

theorem arc {b z y : ℝ} (hb : 0 < b) (he : z^2 = y) :
    (1 - b) * (1 - y / b) ≤ (1 - z)^2 := by
  rw [← he]
  field_simp
  linarith only [sq_nonneg (z - b)]

theorem separate {s d y : ℝ} (hs : 1 ≤ s) (hy : 0 ≤ y) (hy' : y < 1)
    (hsy : s * y < 1) (h : d * (1 - y^2) < (1 - s * y)^2) :
    0 < s - (s^2 + d) * y := by
  have hp : 0 < 1 - y^2 := by nlinarith only [hy,hy']
  apply (mul_pos_iff_of_pos_right hp).mp
  linarith only [mul_pos (sub_pos.mpr (hy'.trans_le hs)) (sub_pos.mpr hsy),
    mul_le_mul_of_nonneg_left h.le hy]

theorem invert {g q d : ℝ} (hg : 1 ≤ g) (hq : 0 ≤ q) (hq' : q < 1)
    (hd : 0 ≤ d) (hs : g * q < 1)
    (h : d * (1 - q) < (1 - Real.sqrt g * Real.sqrt q)^2) :
    q ≤ ((Real.sqrt g - Real.sqrt (d * (g - 1 + d))) / (g + d))^2 := by
  have hp := one_pos.trans_le hg
  have hh := Real.sq_sqrt hq
  have he := Real.sq_sqrt hp.le
  have hz : Real.sqrt g * Real.sqrt q < 1 := by
    rw [← Real.sqrt_mul hp.le]
    simpa using (Real.sqrt_lt_sqrt (mul_nonneg hp.le hq) hs)
  have ht := separate (Real.one_le_sqrt.mpr hg) (Real.sqrt_nonneg q)
    (by simpa using Real.sqrt_lt_sqrt hq hq') hz (d := d) (by rwa [hh])
  rw [he] at ht
  have hs' : Real.sqrt (d * (g - 1 + d)) ≤ Real.sqrt g - (g + d) * Real.sqrt q := by
    rw [Real.sqrt_le_iff]
    refine ⟨ht.le,?_⟩
    have hf := mul_lt_mul_of_pos_left h (add_pos_of_pos_of_nonneg hp hd)
    rw [sub_sq,mul_pow,he,hh] at hf
    rw [sub_sq,he,mul_pow,hh]
    linarith only [hf]
  have hr : Real.sqrt q ≤ (Real.sqrt g - Real.sqrt (d * (g - 1 + d))) / (g + d) := by
    rw [le_div_iff₀ (add_pos_of_pos_of_nonneg hp hd)]
    linarith only [hs']
  exact hh.symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr _)

end SPR.N9.SingleEnclosure
end
