import Mathlib.Tactic

/-!
# A two-point cut for the third inequality

Moving each simple quotient in the favorable direction would lose
the factor (s-e). Use the common secant first. Retain the saving in
the product of the two simple factors when the roots are separated.
-/

noncomputable section
namespace SPR.N9.PeakChart

variable {r c u s e z L h R P θ : ℝ}

theorem cut {m : ℝ} (hr : 0 < r) (hrc : r < c) (hcu : c < u) (hus : u < s)
    (hsz : s < z) (hz : z < L) (hl : L < h) (he : e < u) (hm : 0 < m)
    (hs : (s - u) * (h - u) * (z - e) * (L - e) < (z - u) * (L - u) * (h - e) * (s - e))
    (hp : (u - R) * (u - P) ≤ m * (u - c) * (u - e))
    (ht : θ * (u * (u - c) * (L - u) * (u - e)) * (z - u) <
      (u - r) * (s - u) * (h - u) * (u - R) * (u - P)) :
    θ * s * (z - e) * (L - e) < (s - r) * m * (h - e) * (s - e) := by
  have hu := (hr.trans hrc).trans hcu
  have hu' := sub_pos.mpr (hrc.trans hcu)
  have hc := sub_pos.mpr hcu
  have su := sub_pos.mpr hus
  have se := sub_pos.mpr (he.trans hus)
  have ze := sub_pos.mpr ((he.trans hus).trans hsz)
  have le' := sub_pos.mpr (((he.trans hus).trans hsz).trans hz)
  have zu := sub_pos.mpr (hus.trans hsz)
  have lu := sub_pos.mpr ((hus.trans hsz).trans hz)
  have h₁ : θ * u * (L - u) * (z - u) < (u - r) * (s - u) * (h - u) * m := by
    apply lt_of_mul_lt_mul_right _ (mul_pos hc (sub_pos.mpr he)).le
    linarith only [ht,mul_le_mul_of_nonneg_left hp
      (mul_pos (mul_pos hu' su) (sub_pos.mpr (((hus.trans hsz).trans hz).trans hl))).le]
  have h₂ : θ * u * (z - e) * (L - e) < (u - r) * m * (h - e) * (s - e) := by
    apply lt_of_mul_lt_mul_right _ (mul_pos zu lu).le
    linarith only [mul_lt_mul_of_pos_right h₁ (mul_pos ze le'),
      mul_lt_mul_of_pos_left hs (mul_pos hu' hm)]
  apply lt_of_mul_lt_mul_left _ hu.le
  linarith only [mul_lt_mul_of_pos_right h₂ (hu.trans hus),
    mul_pos (mul_pos (mul_pos hr su) hm)
      (mul_pos (sub_pos.mpr ((((he.trans hus).trans hsz).trans hz).trans hl)) se)]

/-- With overlapping low gaps the product costs at most one. -/
theorem overlap (hc : c < P) (he : e < P) (hu : P < u) (hh : c + e ≤ P + R) :
    (u - R) * (u - P) ≤ 1 * (u - c) * (u - e) := by
  linarith only [mul_pos (sub_pos.mpr hc) (sub_pos.mpr he),
    mul_le_mul_of_nonneg_right hh (sub_pos.mpr hu).le]

/-- Allow any lower estimate on twice the geometric mean of the gaps. -/
theorem separate {d : ℝ} (hc : c < P) (he : e < P)
    (hd : 0 ≤ d) (hh : 2 * P - c - e + d < P - R)
    (hw : d ^ 2 * (P - R) ≤ 4 * (P - c) * (P - e) * (P - R - (2 * P - c - e + d))) :
    (u - R) * (u - P) ≤ ((P - R)/(2 * P - c - e + d)) * (u - c) * (u - e) := by
  have ht : 0 < 2 * P - c - e + d := by linarith
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hh)
  linarith only [mul_le_mul_of_nonneg_right hw (ht.trans hh).le,
    sq_nonneg (2 * (P - R - (2 * P - c - e + d)) * (u - P) - d * (P - R))]
end SPR.N9.PeakChart
end
