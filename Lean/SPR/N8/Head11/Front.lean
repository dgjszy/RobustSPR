import SPR.N8.Head11.Pair
import SPR.N8.Head11.Signs

/-!
# The reduced necessary inequality on the first chord
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Five View Chord Middle

namespace Bands

variable {K : Box 8} {W : Witness K} {o : Bool} {B : Data} {b : ℝ} (Z : Bands W o B b)

include Z

def First (W : Witness K) (o : Bool) (B : Data) (b : ℝ) :=
  ratio B.a b (View.spectrum K W.poly o false false) * ratio B.a b (E K o true) <
    b / B.a * (ratio B.a b (od o (oddAxis W.poly)) * ratio B.a b (H K o false)*
      ratio B.a b (E K o false))

theorem front (hh : First W o B b) :
    let d := Chord.dist B.a b
    d B.τ * d B.y * (B.L.val b / B.L.val B.a) < b / B.a * d (W.band o 5 false) := by
  unfold First at hh
  rw [← mul_assoc,← mul_assoc,Z.odd_ratio B.apos Z.bp,mul_assoc (b/B.a),mul_assoc (b/B.a),
    Z.base_ratio B.apos Z.bp] at hh
  have hp := mul_le_mul_of_nonneg_left Z.pair (div_pos Z.bp B.apos).le
  have hh' := hh.trans_le hp
  have hr : 0 < ratio B.a b (E K o true) := by
    have hn : 0 ≤ ratio B.a b (E K o true) := div_nonneg (abs_nonneg _) (abs_nonneg _)
    refine lt_of_le_of_ne hn ?_
    intro he
    rw [← he] at hh'
    simp at hh'
  apply lt_of_mul_lt_mul_right _ (mul_pos (mul_pos (mul_pos (dist_pos B.τa Z.ab)
    (sq_pos_of_pos (dist_small Z.ab (Z.bc.trans B.cx)).1))
    (dist_small Z.ab (Z.bc.trans (B.cx.trans B.xy))).1) hr).le
  dsimp only at *
  linarith only [hh']

end Bands

end
end SPR.N8.Head11
