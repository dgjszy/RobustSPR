import Mathlib.Tactic

/-!
# Coordinates based at two internal poles

An early root has a coordinate in (0,1), a middle root a negative
coordinate, and a late root a coordinate strictly larger than one.
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section


def chi (c d t : ℝ) := (t-c)/(t-d)
def mid (c d t : ℝ) := -chi c d t

variable {c d t u : ℝ}

theorem chi_first (_ht : t < c) (_hc : c < d) :
    chi c d t = (c - t) / (d - t) := by
  rw [chi,← neg_sub c,← neg_sub d,neg_div_neg_eq]

theorem chi_pos (ht : t < c) (hc : c < d) : 0 < chi c d t := by
  rw [chi_first ht hc]
  exact div_pos (sub_pos.mpr ht) (sub_pos.mpr (ht.trans hc))

theorem chi_lt (ht : t < u) (hu : u < c) (hc : c < d) :
    chi c d u < chi c d t := by
  rw [chi_first hu hc,chi_first (ht.trans hu) hc,div_lt_div_iff₀
    (sub_pos.mpr (hu.trans hc)) (sub_pos.mpr (ht.trans (hu.trans hc)))]
  linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hc)]

theorem mid_eq (c d t : ℝ) : mid c d t = (t - c) / (d - t) := by
  rw [mid,chi,← neg_sub d,div_neg,neg_neg]

theorem mid_pos (h : c < t) (ht : t < d) : 0 < mid c d t := by
  rw [mid_eq]
  exact div_pos (sub_pos.mpr h) (sub_pos.mpr ht)

theorem mid_lt (h : c < t) (ht : t < u) (hu : u < d) : mid c d t < mid c d u := by
  rw [mid_eq,mid_eq,div_lt_div_iff₀ (sub_pos.mpr (ht.trans hu)) (sub_pos.mpr hu)]
  linarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr (h.trans (ht.trans hu)))]

theorem chi_one (h : c < d) (ht : d < t) : 1 < chi c d t :=
  (one_lt_div (sub_pos.mpr ht)).mpr (sub_lt_sub_left h _)

theorem chi_late (h : c < d) (ht : d < t) (hu : t < u) : chi c d u < chi c d t := by
  rw [chi,chi,div_lt_div_iff₀ (sub_pos.mpr (ht.trans hu)) (sub_pos.mpr ht)]
  linarith only [mul_pos (sub_pos.mpr hu) (sub_pos.mpr h)]

/-- The single inverse transformation used on both windows and at the poles. -/
def node (c d s y z : ℝ) := (d*y+c*s*z)/(y+s*z)

theorem node_id {s y z : ℝ} (hd : t ≠ d) (hp : y + s * z ≠ 0) :
    (t - node c d s y z) * (y + s * z) = (t - d) * (y + s * chi c d t * z) := by
  have := sub_ne_zero.mpr hd
  unfold node chi
  field_simp
  ring

end
end SPR.N8.Horizontal
