import SPR.N9.SingleCalc.Price
import SPR.N9.WindowProof.Rules

/-!
# Minimizing the dependence on the common point

The inequality b(1−Y) ≤ wY is the relaxation of an equality at the
physical point. No division by b occurs in the interior estimate.
-/

noncomputable section
namespace SPR.N9.SingleBill
open Dyadic SingleCalc WindowProof
variable {a b z g w Y : ℝ}

theorem boundary (ha : 0 ≤ a) (hb : 0 < b) (hz : 0 ≤ z)
    (hg : 0 ≤ g) (hw : a ≤ w) (hy : b * (1 - Y) ≤ w * Y)
    (hc : g * b ≤ z * (b + a)^2) :
    a * z + g * b / (b + a) ≤ g * Y + w * z := by
  have he := add_pos_of_pos_of_nonneg hb ha
  have hf := add_pos_of_pos_of_nonneg hb (ha.trans hw)
  have hh : g * b ≤ g * Y * (b + w) := by
    linarith only [mul_le_mul_of_nonneg_left hy hg]
  rw [← le_sub_iff_add_le',div_le_iff₀ he]
  apply (mul_le_mul_iff_left₀ hf).mp
  linarith only [mul_le_mul_of_nonneg_right hh he.le,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hw),
    mul_nonneg (sq_nonneg (w - a)) (mul_nonneg hz he.le)]

theorem interior (hb : 0 ≤ b) (hz : 0 ≤ z) (hg : 0 ≤ g)
    (hw : 0 ≤ w) (hY : 0 ≤ Y) (hy : b * (1 - Y) ≤ w * Y) :
    2 * Real.sqrt (g * b * z) - b * z ≤ g * Y + w * z := by
  have he : g * b * z ≤ g * Y * ((b + w) * z) := by
    linarith only [mul_le_mul_of_nonneg_left hy (mul_nonneg hg hz)]
  have hh : Real.sqrt (g * b * z) ≤ (g * Y + (b + w) * z) / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    linarith only [he,sq_nonneg (g * Y - (b + w) * z)]
  linarith only [hh]

theorem at_boundary {a b z g : ℕ}
    (h : scale * g * b ≤ z * (b + a)^2) :
    val g * val b ≤ val z * (val b + val a)^2 := by
  have hp := pos
  have hh : (scale:ℝ) * g * b ≤ (z:ℝ) * (b + a:ℝ)^2 := by exact_mod_cast h
  unfold val
  rw [← add_div]
  field_simp
  linarith only [hh]

end SPR.N9.SingleBill
end
