import SPR.N9.FreeChord.Interpolation

/-!
# Keeping the true third upper root in the seventh contact
-/

noncomputable section
namespace SPR.N9.FreeChord
namespace Chord
variable (F : Chord)

def rebate := (1 - F.d * F.S) * (1 - F.C)
def excess (X : ℝ) := (F.L * X - 1) * (X - F.C) * (1 - F.d * F.S * (1 - F.T * X))/
  ((1 - F.S * X) * (1 - F.T * X))

theorem seventh_eq {X : ℝ} (hx : 1 < X) (hs : F.S * X < 1) :
    X * F.quote X = F.offset - F.rebate + F.d * F.L * (X - 1) - F.excess X := by
  have ht := sub_pos.mpr (F.before_T (one_pos.trans hx) hs)
  have hp := sub_pos.mpr hs
  have hd := sub_pos.mpr F.ts
  have ht' : 0 < 1 - X * F.T := by simpa only [mul_comm X] using ht
  have hp' : 0 < 1 - X * F.S := by simpa only [mul_comm X] using hp
  unfold quote weight rebate offset excess
  field_simp
  ring

theorem excess_pos {X : ℝ} (hx : 1 < X) (hs : F.S * X < 1) (hw : F.d * F.S ≤ 1) :
    0 < F.excess X := by
  have hx' := one_pos.trans hx
  have ht := sub_pos.mpr (F.before_T hx' hs)
  have he : F.d * F.S * (1 - F.T * X) < 1 := by
    refine (mul_le_of_le_one_left ht.le hw).trans_lt ?_
    exact sub_lt_self _ (mul_pos F.tp hx')
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr (one_lt_mul_of_lt_of_le F.lo hx.le))
    (sub_pos.mpr (F.co.trans hx))) (sub_pos.mpr he)) (mul_pos (sub_pos.mpr hs) ht)

theorem seventh_upper {X : ℝ} (hx : 1 < X) (hs : F.S * X < 1) (hw : F.d * F.S ≤ 1) :
    X * F.quote X < F.offset - F.rebate + F.d * F.L * (X - 1) := by
  rw [F.seventh_eq hx hs]
  exact sub_lt_self _ (F.excess_pos hx hs hw)

end Chord

end SPR.N9.FreeChord
end
