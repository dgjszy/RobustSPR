import SPR.N9.SingleBill.Minimum

/-!
# From a rounded price to the real affine bill
-/

noncomputable section
namespace SPR.N9.SingleBill
open Dyadic SingleCalc WindowProof
variable {a b z g B r : ℕ} {w Y : ℝ}

theorem tail_le (hw : val a ≤ w) (hY : 0 ≤ Y) (hy : val b * (1 - Y) ≤ w * Y) :
    val (2 * rootD (pre g b z) - mulU b z) ≤ val g * Y + w * val z := by
  have hp := (nn a).trans hw
  have hh : val (rootD (pre g b z)) ≤ Real.sqrt (val g * val b * val z) :=
    (root_lower _).trans (Real.sqrt_le_sqrt
      (prod_lower (mul_lower _ _) le_rfl))
  apply clip (add_nonneg (mul_nonneg (nn _) hY) (mul_nonneg hp (nn _)))
  rw [twice]
  linarith only [hh,mul_upper b z,interior (nn b) (nn z) (nn g) hp hY hy]

theorem exact_le (hw : val a ≤ w) (hY : 0 ≤ Y)
    (hy : val b * (1 - Y) ≤ w * Y) :
    val (price B z r a b) ≤ val (mulD B (scale - r))+ (val (mulD B r) * Y + w * val z) := by
  unfold price
  dsimp only
  split
  · rw [sum]
    apply add_le_add le_rfl
    exact (prod_lower hw le_rfl).trans (le_add_of_nonneg_left (mul_nonneg (nn _) hY))
  rename_i hb
  split
  · rename_i hc
    rw [sum,sum,add_assoc]
    apply add_le_add le_rfl
    have hp := positive.mpr (Nat.pos_of_ne_zero (by simpa using hb : b ≠ 0))
    refine le_trans ?_ (boundary (nn a) hp (nn z) (nn _) hw hy
      (at_boundary (Nat.ble_eq.mp hc)))
    exact add_le_add (mul_lower _ _) (ratio_lower (mul_lower _ _) (sum b a).ge
      (add_pos_of_pos_of_nonneg hp (nn a)))
  rw [sum]
  exact add_le_add le_rfl (tail_le hw hY hy)

def line (r y : ℝ) := 1 - r * (1 - y)

theorem line_nonneg {r : ℝ} (hr : r ≤ 1) (hy : 0 ≤ Y) (hh : Y ≤ 1) :
    0 ≤ line r Y :=
  sub_nonneg.mpr ((mul_le_of_le_one_left (sub_nonneg.mpr hh) hr).trans (sub_le_self _ hy))

theorem price_le (hw : val a ≤ w) (hY : 0 ≤ Y)
    (hy : val b * (1 - Y) ≤ w * Y) (hr : val r ≤ 1) :
    val (price B z r a b) ≤ val B * line (val r) Y + w * val z := by
  refine (exact_le hw hY hy).trans ?_
  have hd := prod_lower (le_refl (val B)) (diff_lower unit.le (le_refl (val r)) hr)
  unfold line
  linarith only [hd,mul_le_mul_of_nonneg_right (mul_lower B r) hY]

end SPR.N9.SingleBill
end
