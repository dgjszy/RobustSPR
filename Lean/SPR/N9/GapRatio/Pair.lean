import SPR.N9.Terminal.Weak

/-!
# A cubic quotient at two contacts in cell four

Write the ratio as a product of a short cubic quotient and increasing factors.
The two contacts lie on opposite sides of both inner roots.
-/
namespace SPR.N9.GapRatio
noncomputable section

/-- The early factor can increase up to a single geometric mean. -/
def head (s c ξ t : ℝ) := (t - s) / ((t - c) * (t - ξ))

/-- The complementary late factor. -/
def tail (h Y d t : ℝ) := (h - t) * (Y - t) / (d - t)

/-- The part of the quotient that need not increase. -/
def core (s c ξ h Y d t : ℝ) := head s c ξ t * tail h Y d t

variable {s c ξ h Y d u v : ℝ}

theorem hp (hc : c < s) (he : ξ < s) (hu : s < u) : 0 < head s c ξ u :=
  div_pos (sub_pos.mpr hu) (mul_pos (sub_pos.mpr (hc.trans hu)) (sub_pos.mpr (he.trans hu)))

theorem tp (hh : d < h) (hy : d < Y) (hd : u < d) : 0 < tail h Y d u :=
  div_pos (mul_pos (sub_pos.mpr (hd.trans hh)) (sub_pos.mpr (hd.trans hy))) (sub_pos.mpr hd)

theorem head_le (hc : c < s) (he : ξ < s) (hu : s < u) (huv : u < v)
    (hr : (v - s) * (u - s) ≤ (s - c) * (s - ξ)) :
    head s c ξ u ≤ head s c ξ v := by
  unfold head
  rw [div_le_div_iff₀
    (mul_pos (sub_pos.mpr (hc.trans hu)) (sub_pos.mpr (he.trans hu)))
    (mul_pos (sub_pos.mpr (hc.trans (hu.trans huv))) (sub_pos.mpr (he.trans (hu.trans huv))))]
  linear_combination (v - u) * hr

theorem tail_le (huv : u < v) (hd : v < d)
    (hr : (d - v) * (d - u) ≤ (h - d) * (Y - d)) :
    tail h Y d u ≤ tail h Y d v := by
  unfold tail
  rw [div_le_div_iff₀ (sub_pos.mpr (huv.trans hd)) (sub_pos.mpr hd)]
  linear_combination (v - u) * hr

/-- The two contacts require a reversed product of distances on at least one side. -/
theorem either_side (hc : c < s) (he : ξ < s) (hu : s < u) (huv : u < v)
    (hd : v < d) (hh : d < h) (hy : d < Y)
    (drop : core s c ξ h Y d v < core s c ξ h Y d u) :
    (s - c) * (s - ξ) < (v - s) * (u - s) ∨ (h - d) * (Y - d) < (d - v) * (d - u) := by
  by_contra! hn
  exact drop.not_ge (mul_le_mul (head_le hc he hu huv hn.1) (tail_le huv hd hn.2)
    (tp hh hy (huv.trans hd)).le (hp hc he (hu.trans huv)).le)

end
end SPR.N9.GapRatio
