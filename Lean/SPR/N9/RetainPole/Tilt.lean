import SPR.N9.RetainPole.Ratio

/-!
# The extra slope contributed by the last pole

The coefficient below uses s in place of the unknown u. It is strictly
smaller than the actual relative slope between the two readings.
-/
namespace SPR.N9.RetainPole
noncomputable section
open GapCost GapRatio

def rate (s v j l : ℝ) := (l - j) / ((j - v) * (l - s))

variable {s u v j l U V A B F : ℝ}

theorem rate_pos (hs : s < v) (hv : v < j) (hl : j < l) : 0 < rate s v j l :=
  div_pos (sub_pos.mpr hl) (mul_pos (sub_pos.mpr hv) (sub_pos.mpr (hs.trans (hv.trans hl))))

theorem secant (hs : s < u) (hu : u < v) (hv : v < j) (hl : j < l) :
    pole j l u * (1 + (v - u) * rate s v j l) < pole j l v := by
  have ha := sub_pos.mpr (hu.trans hv)
  have hb := sub_pos.mpr hv
  have hc := sub_pos.mpr (hs.trans (hu.trans (hv.trans hl)))
  unfold pole rate
  field_simp
  linarith only [mul_pos (mul_pos (sub_pos.mpr hs) (sub_pos.mpr hu)) (sub_pos.mpr hl)]

/-- The first angle is used only with its known sign. -/
theorem tilt (hs : s < u) (hu : u < v) (hv : v < j) (hl : j < l)
    (ha : 0 < U) (hb : 0 < B) (hf : 0 ≤ F)
    (hi : (v - u) * F < (u - s) * (V / U - 1))
    (he : V * B * pole j l v < U * A * pole j l u) :
    (v - u) * F * B <
      (u - s) * (A - B - (v - u) * rate s v j l * B) := by
  have hd := sub_pos.mpr hu
  have ht := sub_pos.mpr hs
  have hg := sub_pos.mp (pos_of_mul_pos_right
    ((mul_nonneg hd.le hf).trans_lt hi) ht.le)
  have hp : 0 < pole j l u :=
    div_pos (sub_pos.mpr (hu.trans (hv.trans hl))) (sub_pos.mpr (hu.trans hv))
  have hz := rate_pos (hs.trans hu) hv hl
  have h₀ : V / U * B * pole j l v < A * pole j l u := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ ha]
    exact he.trans_eq (by ring)
  have h₁ : V / U * B * (1 + (v - u) * rate s v j l) < A := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_assoc, mul_comm _ (pole _ _ _)]
    exact (mul_lt_mul_of_pos_left (secant hs hu hv hl)
      (mul_pos (zero_lt_one.trans hg) hb)).trans h₀
  have h₂ := mul_lt_mul_of_pos_right hg (mul_pos (mul_pos hd hz) hb)
  linarith only [mul_lt_mul_of_pos_right hi hb, mul_lt_mul_of_pos_left h₁ ht,
    mul_lt_mul_of_pos_left h₂ ht]

end
end SPR.N9.RetainPole
