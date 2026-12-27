import Mathlib.Tactic

/-!
# The two-sided free secant with its exact residual

First remove the positive distance between the two physical contacts.
Keep the extra term involving the first weak root. Only the subsequent
bounds allow this term to be dropped.
-/

namespace SPR.N9.Chord9.Window

variable {r c s e v f z h l u : ℝ}

/-- Difference of the actual prices, with the separation factored out. -/
theorem exact_gap (hcv : c < v) (hev : e < v) (hvf : v < f)
    (hd : (f - r) * (f - s) * (h - f) / ((f - c) * (f - e)) <
      (v - r) * (v - s) * (h - v) / ((v - c) * (v - e))) :
    (f - s) * (h - f) * (v - e) * (v - c) <
      (v - r) * ((v - s) * (f - c) * (h - e) - (s - c) * (v - e) * (h - f)) := by
  rw [div_lt_div_iff₀ (mul_pos (sub_pos.mpr (hcv.trans hvf)) (sub_pos.mpr (hev.trans hvf)))
    (mul_pos (sub_pos.mpr hcv) (sub_pos.mpr hev))] at hd
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hvf).le
  linarith only [hd]

/-- Independent of the value of the first weak root after removal. -/
theorem strip (hrv : r < v) (hcv : c < v) (hev : e < v) (hsv : s < v) (hvf : v < f)
    (hfh : f < h)
    (hd : (f - r) * (f - s) * (h - f) / ((f - c) * (f - e)) <
      (v - r) * (v - s) * (h - v) / ((v - c) * (v - e))) :
    (s - c) * (v - e) * (h - f) < (v - s) * (f - c) * (h - e) := by
  have hp := mul_pos (mul_pos (mul_pos (sub_pos.mpr (hsv.trans hvf)) (sub_pos.mpr hfh))
    (sub_pos.mpr hev)) (sub_pos.mpr hcv)
  exact sub_pos.mp (pos_of_mul_pos_right (hp.trans (exact_gap hcv hev hvf hd))
    (sub_pos.mpr hrv).le)

/-- Moving v to the right is valid only because e is below s. -/
theorem move_left (hes : e < s) (hsv : s < v) (hvz : v < z) (hcf : c < f) (heh : e < h)
    (hd : (s - c) * (v - e) * (h - f) < (v - s) * (f - c) * (h - e)) :
    (s - c) * (z - e) * (h - f) < (z - s) * (f - c) * (h - e) := by
  have ht := mul_pos (sub_pos.mpr hvz) (sub_pos.mpr hes)
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (hes.trans hsv)).le
  linarith only [mul_lt_mul_of_pos_left hd (sub_pos.mpr (hes.trans (hsv.trans hvz))),
    mul_pos ht (mul_pos (sub_pos.mpr hcf) (sub_pos.mpr heh))]

theorem move_right (hcs : c < s) (hes : e < s) (hsz : s < z) (hfl : f < l) (heh : e < h)
    (hd : (s - c) * (z - e) * (h - f) < (z - s) * (f - c) * (h - e)) :
    (s - c) * (z - e) * (h - l) < (z - s) * (l - c) * (h - e) := by
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_left hfl _)
    (mul_pos (sub_pos.mpr hcs) (sub_pos.mpr (hes.trans hsz)))).trans
    (hd.trans (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (sub_lt_sub_right hfl _) (sub_pos.mpr hsz)) (sub_pos.mpr heh)))

/-- Transfer the same bound to the third physical position. -/
theorem earlier (hcu : c < u) (hus : u < s) (hes : e < s) (hsz : s < z)
    (hzl : z < l) (hlh : l < h)
    (hd : (s - c) * (z - e) * (h - l) < (z - s) * (l - c) * (h - e)) :
    (s - u) * (h - u) * (z - e) < (z - u) * (l - u) * (h - e) := by
  have hm := mul_pos (sub_pos.mpr hcu) (sub_pos.mpr (hsz.trans hzl))
  have hu := sub_pos.mpr (hus.trans (hsz.trans hzl))
  have h₁ : (s - u) * (z - e) * (h - l) < (z - s) * (l - u) * (h - e) := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (hcu.trans (hus.trans (hsz.trans hzl)))).le
    linarith only [mul_lt_mul_of_pos_left hd hu,
      mul_pos hm (mul_pos (sub_pos.mpr (hes.trans hsz)) (sub_pos.mpr hlh))]
  linarith only [h₁,mul_pos (mul_pos (sub_pos.mpr hus) hu) (sub_pos.mpr (hzl.trans hlh))]

end SPR.N9.Chord9.Window
