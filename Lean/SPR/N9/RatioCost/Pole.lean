import SPR.N9.RatioCost.Drop

/-!
# Multiplying a model by a reciprocal affine factor
-/
namespace SPR.N9.RatioCost
noncomputable section

namespace Finite
variable {x y z r s t a : ℝ}

theorem pole_left (P : Pair x y r s) (ha : 0 ≤ a) :
    drop x y (pole a x r) (pole a y s) =
      (a * s + scale a x r * drop x y r s) / (1 + a * s) := by
  have hx := P.diff
  have hr := den ha P.rp
  have hs := den ha P.sp
  unfold drop pole scale
  field_simp
  ring

theorem pole_right (P : Pair x y r s) (ha : 0 ≤ a) :
    drop x y (pole a x r) (pole a y s) =
      (a * r + scale a y s * drop x y r s) / (1 + a * r) := by
  have hx := P.diff
  have hr := den ha P.rp
  have hs := den ha P.sp
  unfold drop pole scale
  field_simp
  ring

theorem pair_of_drop (hx : 0 < x) (hy : x < y) (hu : y < 1) (hs : 0 < s)
    (hp : 0 < drop x y r s) (hl : drop x y r s ≤ 1) : Pair x y r s := by
  have h := sub_pos.mpr hy
  rw [drop,div_le_one h] at hl
  rw [drop,lt_div_iff₀ h,zero_mul] at hp
  exact ⟨hx,hy,hu,hs,sub_pos.mp hp,by linarith only [hl]⟩

theorem Pair.add_pole (P : Pair x y r s) (ha : 0 ≤ a) (hu : a ≤ 1) :
    Pair x y (pole a x r) (pole a y s) := by
  refine pair_of_drop P.xp P.xy P.y1
    (div_pos (mul_pos (num hu P.yp P.y1) P.sp) (den ha P.sp)) ?_ ?_
  · rw [pole_left P ha]
    exact div_pos (add_pos_of_nonneg_of_pos (mul_nonneg ha P.sp.le)
      (mul_pos (larger hu ha P.xp P.x1 P.rp) P.pos)) (den ha P.sp)
  rw [pole_left P ha,div_le_one (den ha P.sp)]
  linarith only [(mul_le_of_le_one_left P.pos.le (smaller ha P.xp P.rp)).trans P.bound]

theorem Chain.add_pole (C : Chain x y z r s t) (ha : 0 ≤ a) (hu : a ≤ 1) :
    Chain x y z (pole a x r) (pole a y s) (pole a z t) := by
  refine ⟨C.left.add_pole ha hu,C.right.add_pole ha hu,?_⟩
  rw [pole_right C.right ha,pole_left C.left ha]
  exact div_le_div_of_nonneg_right (add_le_add_right
    (mul_le_mul ((C.right.order ha).trans (C.left.order ha)) C.bend C.right.pos.le
      (larger hu ha C.left.xp C.left.x1 C.left.rp).le) _) (den ha C.left.sp).le

end Finite

end
end SPR.N9.RatioCost
