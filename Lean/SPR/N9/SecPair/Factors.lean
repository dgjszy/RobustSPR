import SPR.N9.SecPair.Obstruction

/-!
# Comparing two linear factors and their first derivatives
-/
namespace SPR.N9.SecPair
noncomputable section

namespace Span
variable (P : Span)

theorem pole {a : ℝ} (ha : a < P.p) : Down (P.shift a)⁻¹ where
  pos i := inv_pos.mpr (P.away ha i)
  falls := (inv_anti₀ (sub_pos.mpr ha) (sub_le_sub_right P.lt.le a))
  slope i := by
    rw [dot_inv,dot_shift,mul_one]
    exact neg_nonpos.mpr (mul_self_nonneg _)

theorem pole_strict {a : ℝ} (ha : a < P.p) :
    val (P.shift a)⁻¹ true < val (P.shift a)⁻¹ false :=
  inv_lt_inv₀ (sub_pos.mpr (ha.trans P.lt)) (sub_pos.mpr ha) |>.mpr
    (sub_lt_sub_right P.lt a)

theorem ratio {a b : ℝ} (hab : a ≤ b) (hb : b < P.p) :
    Down (P.shift a * (P.shift b)⁻¹) where
  pos i := mul_pos (P.away (hab.trans_lt hb) i) ((P.pole hb).pos i)
  falls := by
    simp only [val_mul,val_shift,high,low,val_inv,← div_eq_mul_inv]
    rw [div_le_div_iff₀ (sub_pos.mpr (hb.trans P.lt)) (sub_pos.mpr hb)]
    linarith only [mul_nonneg (sub_nonneg.mpr hab) P.pos.le,
      mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr P.lt.le)]
  slope i := by
    have hp := P.away hb i
    rw [dot_mul,dot_inv,dot_shift,dot_shift,val_inv]
    field_simp
    simp only [val_shift]
    linarith only [hab]

theorem finalFactor {l : ℝ} (hl : P.q < l) : Down (-P.shift l) where
  pos i := neg_pos.mpr (sub_neg.mpr ((P.upper i).trans_lt hl))
  falls := neg_le_neg (sub_le_sub_right P.lt.le l)
  slope i := by simp

theorem finalStrict (l : ℝ) : val (-P.shift l) true < val (-P.shift l) false :=
  neg_lt_neg (sub_lt_sub_right P.lt l)

end Span

end
end SPR.N9.SecPair
