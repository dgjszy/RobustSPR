import SPR.N7.Raw.Word
import SPR.General.Regular.Roots
import SPR.N7.PhysicalReversal

/-!
# Reversal of the same ordered eight contacts

Reflection through degree seven interchanges the two axes with a
common negative factor. At a reciprocal frequency the height becomes
minus the old squared frequency times the height, divided by the
positive reference normalization. The old sixth row (numbered from
zero) is now row one. One axis sign determines its cell.
-/

namespace SPR.N7.Raw

open Polynomial General General.Regular General.RadiusBound General.WideBoxes

noncomputable section

variable {a b : ℝ[X]} {K : RawBox 7} {w l r : ℝ}

theorem reversed_even (ha : a.natDegree ≤ 7) (hw : 0 < w) :
    (evenAxis (reflect 7 a)).eval (w⁻¹ ^ 2) =
      -((w ^ 2)⁻¹ ^ 3 * (oddAxis a).eval (w ^ 2)) := by
  rw [(axes_reflect_seven ha).1, eval_neg, inv_pow,
    eval_reflect_inverse (k := 3) (oddAxis_degree_le ha) (sq_pos_of_pos hw).ne']

theorem reversed_odd (ha : a.natDegree ≤ 7) (hw : 0 < w) :
    (oddAxis (reflect 7 a)).eval (w⁻¹ ^ 2) =
      -((w ^ 2)⁻¹ ^ 3 * (evenAxis a).eval (w ^ 2)) := by
  rw [(axes_reflect_seven ha).2, eval_neg, inv_pow,
    eval_reflect_inverse (k := 3) (evenAxis_degree_le ha) (sq_pos_of_pos hw).ne']

/-- The very same source, reversed without any independent rescaling. -/
theorem reverse_contact (R : Contact K b a w l) (hd : b.natDegree ≤ 7) (hr : 0 < r) :
    Contact K.flip (C r * reflect 7 b) (reflect 7 a) w⁻¹ (-(w^2) * l / r) := by
  have hw := R.pos
  refine ⟨RawBox.mem_flip R.mem, inv_pos.mpr hw,
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sq_pos_of_pos hw).ne') R.height) hr.ne',
    ?_, ?_⟩
  · rw [reversed_even R.mem.1.le hw, odd_scale, eval_C_mul, reversed_odd hd hw, R.odd]
    field_simp
  · rw [reversed_odd R.mem.1.le hw, even_scale, eval_C_mul, reversed_even hd hw, R.even]
    field_simp

variable (D : Diagram 7)

def reverseRows (hr : 0 < r) : Chain D.K.flip (C r * reflect 7 D.ref) where
  source i := reflect 7 (D.rows.source i.rev)
  freq i := (D.rows.freq i.rev)⁻¹
  height i := -(D.t i.rev) * D.rows.height i.rev / r
  ordered := by
    intro i j hij
    exact (inv_lt_inv₀ (D.rows.contact i.rev).pos (D.rows.contact j.rev).pos).mpr
      (D.rows.ordered (Fin.rev_lt_rev.mpr hij))
  contact i := reverse_contact (D.rows.contact i.rev) D.data.degree hr
  sign i := by
    have he : (-1 : ℝ) ^ (7 - i.val) = -(-1 : ℝ) ^ (7 - i.rev.val) := by
      fin_cases i <;> norm_num [Fin.rev]
    rw [he, show -(-1 : ℝ) ^ (7 - i.rev.val) *
      (-(D.t i.rev) * D.rows.height i.rev / r) =
      D.t i.rev * ((-1 : ℝ) ^ (7 - i.rev.val) * D.rows.height i.rev) / r by ring]
    exact div_pos (mul_pos (D.pos i.rev) (D.rows.sign i.rev)) hr

/-- At row one the reference odd axis is positive, so only the first
of the two possible cells survives. -/
theorem first_of_positive (h : 0 < (oddAxis D.ref).eval (D.t 1)) : D.cell 1 = 1 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, ht⟩ := bounds D
  by_contra he
  have hh : D.cell 1 = 2 := by omega
  have hn := (D.signs 1).2
  norm_num [hh, Loss.quadrantOddNegative, h.not_gt] at hn

theorem oriented (hp : P 8) (hl : D.cell 6 = 5) : ∃ A : Diagram 7, Word A := by
  have hf := D.data.toWeak.flip
  obtain ⟨h, hd, hh⟩ := RawBox.strict_high hf.stable hp hf.failed
  have H := Full.of_both hf (higher_of_ratio hf.stable hd hh)
    (show Higher D.K.flip.flip D.high by simpa only [RawBox.flip_flip] using D.data.high)
  obtain ⟨r, hr, hm, hh⟩ := H.normalize
  let A : Diagram 7 := ⟨D.K.flip, _, h, hm, hh, reverseRows D hr⟩
  refine ⟨A, word_of_first A (first_of_positive A ?_)⟩
  have hs := (D.signs 6).1
  norm_num [hl, Loss.quadrantEvenNegative] at hs
  change 0 < (oddAxis (C r * reflect 7 D.ref)).eval ((D.rows.freq 6)⁻¹ ^ 2)
  rw [odd_scale, eval_C_mul, reversed_odd D.data.degree (D.rows.contact 6).pos]
  exact mul_pos hr (neg_pos.mpr
    (mul_neg_of_pos_of_neg (pow_pos (inv_pos.mpr (D.pos 6)) _) hs))

end
end SPR.N7.Raw
