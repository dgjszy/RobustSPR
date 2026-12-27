import SPR.N9.RatioCost.Pole

/-!
# Multiplying a model by an increasing affine factor
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Finite
variable {x y z r s t a : ℝ}

def denom (a x r : ℝ) := 1 + a * (x + r)

theorem grow_left (P : Pair x y r s) (ha : 0 ≤ a) :
    drop x y (grow a x r) (grow a y s) =
      ((1 + a * y) * drop x y r s + a * s) / (denom a x r * denom a y s) := by
  have hx := P.diff
  have hr := den ha (add_pos P.xp P.rp)
  have hs := den ha (add_pos P.yp P.sp)
  unfold drop grow denom
  field_simp
  ring

theorem grow_right (P : Pair x y r s) (ha : 0 ≤ a) :
    drop x y (grow a x r) (grow a y s) =
      ((1 + a * x) * drop x y r s + a * r) / (denom a x r * denom a y s) := by
  have hx := P.diff
  have hr := den ha (add_pos P.xp P.rp)
  have hs := den ha (add_pos P.yp P.sp)
  unfold drop grow denom
  field_simp
  ring

theorem Pair.add_growth (P : Pair x y r s) (ha : 0 ≤ a) :
    Pair x y (grow a x r) (grow a y s) := by
  have hr : 0 < denom a x r := den ha (add_pos P.xp P.rp)
  have hs : 0 < denom a y s := den ha (add_pos P.yp P.sp)
  refine pair_of_drop P.xp P.xy P.y1 (div_pos P.sp hs) ?_ ?_
  · rw [grow_left P ha]
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (den ha P.yp) P.pos)
      (mul_nonneg ha P.sp.le)) (mul_pos hr hs)
  rw [grow_left P ha,div_le_one (mul_pos hr hs)]
  have h₀ : 1 ≤ denom a x r := le_add_of_nonneg_right
    (mul_nonneg ha (add_pos P.xp P.rp).le)
  refine le_trans ?_ (le_mul_of_one_le_left hs.le h₀)
  unfold denom
  linarith only [mul_le_of_le_one_right (den ha P.yp).le P.bound]

theorem Chain.add_growth (C : Chain x y z r s t) (ha : 0 ≤ a) :
    Chain x y z (grow a x r) (grow a y s) (grow a z t) := by
  refine ⟨C.left.add_growth ha,C.right.add_growth ha,?_⟩
  rw [grow_right C.right ha,grow_left C.left ha,mul_comm (denom a y s)]
  have hr : 0 < denom a x r := den ha (add_pos C.left.xp C.left.rp)
  have hs : 0 < denom a y s := den ha (add_pos C.left.yp C.left.sp)
  have hh : denom a x r ≤ denom a z t :=
    add_le_add_right (mul_le_mul_of_nonneg_left (C.left.lip.trans C.right.lip) ha) _
  exact div_le_div₀
    (add_nonneg (mul_pos (den ha C.left.yp) C.left.pos).le (mul_nonneg ha C.left.sp.le))
    (add_le_add_left (mul_le_mul_of_nonneg_left C.bend (den ha C.left.yp).le) _)
    (mul_pos hr hs) (mul_le_mul_of_nonneg_right hh hs.le)

end Finite

end
end SPR.N9.RatioCost
