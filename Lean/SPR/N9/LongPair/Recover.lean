import SPR.N9.LongPair.Joint
import SPR.N9.LongPair.Order

/-!
# Transport the readings with the sign of the moved pair
-/
namespace SPR.N9.LongPair.Chart
noncomputable section

open Polynomial Bands Ratio Shift
variable (C : Chart)

/-- The other six roots of the upper product are unchanged. -/
theorem on_upper {x : ℝ} (h : C.mid x = 0) :
    C.Lp.eval x = (joint C.box C.num).eval x := by
  rw [C.cross,C.original,eval_add,eval_add,eval_mul (p := C.J),
    eval_mul (p := C.F true * C.H true),C.old_value,C.new_value,h]
  ring

theorem kept {x : ℝ} (h : (C.sheet false false).eval x = 0) :
    C.Lp.eval x = (joint C.box C.num).eval x := by
  rw [C.cross,C.original,eval_add,eval_add,eval_mul (p := C.J),
    eval_mul (p := C.F true * C.H true),h,mul_zero,mul_zero]

theorem transfer {x : ℝ} {s : Bool}
    (h : (C.F false*C.H false*C.sheet true true).eval x = 0)
    (hp : 0 < (x-C.ρ)*(x-C.W) * ((x-C.start)*(x-C.farPole)))
    (hs : Signed s ((joint C.box C.num).eval x)) : Signed s (C.Lp.eval x) := by
  rw [C.original,eval_add,h,zero_add,eval_mul,C.old_value,mul_assoc] at hs
  rw [C.cross,eval_add,h,zero_add,eval_mul,C.new_value,mul_assoc]
  apply hs.of_product
  have hn := right_ne_zero_of_mul hs.ne
  have he := mul_pos (mul_pos hp C.move.pos) (sq_pos_of_ne_zero hn)
  convert he using 1
  ring

theorem inside {x : ℝ} (hx : C.start < x) (ht : x ≤ C.q) :
    0 < (x-C.ρ)*(x-C.W) * ((x-C.start)*(x-C.farPole)) :=
  mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
    (sub_pos.mpr (C.start_bounds.1.trans_lt hx)) (sub_neg.mpr (ht.trans_lt C.qW)))
    (mul_neg_of_pos_of_neg (sub_pos.mpr hx) (sub_neg.mpr (ht.trans_lt C.move.pw)))

theorem front {x : ℝ} (hx : x < C.ρ) :
    0 < (x-C.ρ)*(x-C.W) * ((x-C.start)*(x-C.farPole)) := by
  have hu := (hx.trans_le C.start_bounds.1).trans C.start_bounds.2
  have hq := hu.trans (C.ξv.trans (C.vf.trans C.fq₀))
  exact mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr hx) (sub_neg.mpr (hq.trans C.qW)))
    (mul_pos_of_neg_of_neg (sub_neg.mpr (hx.trans_le C.start_bounds.1))
      (sub_neg.mpr (hq.trans C.move.pw)))

end
end SPR.N9.LongPair.Chart
