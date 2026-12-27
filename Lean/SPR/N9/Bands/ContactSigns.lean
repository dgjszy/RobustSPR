import SPR.N9.Bands.Contact

/-!
# Comparison signs at actual physical contacts

The side comparisons reduce to a single square. The symmetric comparison
reduces to the product of the two selected readings and the opposite
pairing. All identities are polynomial, including when a channel elsewhere
vanishes.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss Bands

namespace Bands

theorem side_identity (K : Box 9) (b : ℝ[X]) (odd u v : Bool) :
    side K b odd v =
      face K b odd u v * (edge K odd u + edge K odd (!u)) -
        block b odd * (edge K odd u)^2 := by
  rw [side_ordered K b odd u v,face]
  ring

theorem joint_identity (K : Box 9) (b : ℝ[X]) (u v : Bool) :
    joint K b =
      edge K false u * edge K true v * face K b false (!u) (!v) +
      edge K false (!u) * edge K true (!v) * face K b false u v := by
  rw [joint_ordered K b false u v,face,face]
  simp only [Bool.not_false]
  ring

private theorem product_sign {x y f g : ℝ} {u v : Bool}
    (hx : Signed (!u) x) (hy : Signed (!v) y) (hf : f ≠ 0) (he : x * f + y * g = 0) :
    Signed (u != v) (f * g) := by
  have hp : 0 < -(x * y) * (f * g) := by
    have hz := sq_pos_of_ne_zero (mul_ne_zero hx.ne hf)
    calc
      _ < _ := hz
      _ = _ := by linear_combination (x * f) * he
  have hs := (hx.mul hy).neg.of_product hp
  rwa [show ((! ((!u) == (!v))) = (u != v)) by cases u <;> cases v <;> decide] at hs

end Bands

namespace Realization

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} (R : Realization K b d) {i : Fin 10}

theorem side_sign (hi : d.chart.live i) (odd : Bool) :
    Signed (choice odd (d.cell i))
      ((side K b odd (choice (!odd) (d.cell i))).eval (R.t i)) := by
  rw [side_identity K b odd (choice odd (d.cell i)),eval_sub,eval_mul,R.face_zero hi odd,
    zero_mul,zero_sub,eval_mul,eval_pow,← neg_mul]
  have hs := (R.block_sign hi odd).neg
  rw [Bool.not_not] at hs
  exact hs.right (sq_pos_of_ne_zero (R.axis_ne hi odd))

theorem joint_sign (hi : d.chart.live i) :
    Signed (choice false (d.cell i) != choice true (d.cell i)) ((joint K b).eval (R.t i)) := by
  rw [joint_identity K b (choice false (d.cell i)) (choice true (d.cell i)),
    eval_add,eval_mul,eval_mul,eval_mul]
  have he := R.face_zero hi false
  rw [Bool.not_false] at he
  rw [he,mul_zero,add_zero]
  apply Signed.right _ (R.opposite_pos hi)
  simp only [face,eval_add,eval_mul,Bool.not_false] at he
  exact product_sign (R.block_sign hi false) (R.block_sign hi true) (R.axis_ne hi false) he

end Realization
end SPR.N9

