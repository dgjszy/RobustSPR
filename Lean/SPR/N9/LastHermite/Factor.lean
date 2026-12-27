import SPR.N9.LastHermite.Product

/-!
# Separate the double pole at the third upper contact

Only two residues are needed, both explicit in distances to m.
-/
namespace SPR.N9.LastHermite
noncomputable section
open Polynomial SPR.N8

variable {a b c d j m k p q t : ℝ} {W : ℝ[X]}

def linear (c d j m : ℝ) := (m - c) + (m - d) - (j - m)
def simple (c d j m : ℝ) := (m - c) * (m - d) - (j - m) * ((m - c) + (m - d))
def double (c d j m : ℝ) := (j - m) * (m - c) * (m - d)

def cubic (c d j m t : ℝ) :=
  body (linear c d j m) (simple c d j m) (double c d j m) (t - m)

def change (c d j m t : ℝ) :=
  rate (simple c d j m) (double c d j m) (t - m)

theorem cubic_eq (ht : m < t) :
    cubic c d j m t = (t - c) * (t - d) * (t - j) / (t - m) ^ 2 := by
  have hp := sub_pos.mpr ht
  unfold cubic body linear simple double
  field_simp
  ring

theorem cubic_deriv (ht : m < t) : HasDerivAt (cubic c d j m) (change c d j m t) t := by
  have hp := sub_pos.mpr ht
  have h := (hasDerivAt_id' t).sub_const m
  have h₁ := ((h.add_const (linear c d j m)).add
    ((hasDerivAt_const t (simple c d j m)).div h hp.ne')).sub
    ((hasDerivAt_const t (double c d j m)).div (h.pow 2) (pow_ne_zero _ hp.ne'))
  convert! h₁ using 1
  unfold change rate
  norm_num [Pi.pow_apply]
  field_simp
  ring

theorem mult_eq (ha : a < t) (hb : b < t) (hm : m < t) :
    ((t - a) * (t - b) * (t - m)) ^ 2 * (cubic c d j m t * weight a b k W t) =
      k * ((t - c) * (t - d) * (t - j)) * W.eval t := by
  rw [cubic_eq hm, weight]
  have h₁ := sub_pos.mpr ha
  have h₂ := sub_pos.mpr hb
  have h₃ := sub_pos.mpr hm
  field_simp

theorem weight_diff (ha : a < t) (hb : b < t) :
    DifferentiableAt ℝ (weight a b k W) t := by
  exact ((W.hasDerivAt t).differentiableAt.const_mul _).div
    ((((((hasDerivAt_id' t).sub_const a).differentiableAt).pow 2).mul
      ((((hasDerivAt_id' t).sub_const b).differentiableAt).pow 2)))
    (mul_ne_zero (pow_ne_zero _ (sub_pos.mpr ha).ne') (pow_ne_zero _ (sub_pos.mpr hb).ne'))

end
end SPR.N9.LastHermite
