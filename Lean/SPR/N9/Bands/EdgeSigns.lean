import SPR.N9.Bands.Forms

/-!
# All comparison signs at the true roots

On a band of its own parity a side comparison has the sign opposite
to the endpoint label. The joint comparison has the fixed signs
positive then negative on an even-axis band, and the reverse on the
other bands. The strict conclusions also prove nonvanishing.
-/

namespace SPR.N9.Bands

open Polynomial SPR.General SPR.General.Loss

variable {K : Box 9} {b : ℝ[X]} (h : Reference K b)

theorem side_root (odd v u : Bool) (i : Fin 4) :
    Signed (!u) ((side K b odd v).eval (root h.stable odd u i)) := by
  rw [side_ordered K b odd u v]
  simp only [eval_add,eval_mul,root_eval,mul_zero,zero_mul,zero_add]
  exact (other_end h.stable h odd u i).left (cross_pos h odd u v i)

theorem joint_root (odd u : Bool) (i : Fin 4) :
    Signed ((!u) == (odd == early i)) ((joint K b).eval (root h.stable odd u i)) := by
  rw [joint_ordered K b odd u false]
  simp only [eval_add,eval_mul,root_eval,mul_zero,zero_mul,zero_add]
  rw [mul_right_comm _ ((edge K (!odd) (!false)).eval _)]
  exact ((other_end h.stable h odd u i).left (cross_pos h odd u false i)).mul
    (cross_sign h.stable odd u (!false) i)

theorem joint_first (odd : Bool) (i : Fin 4) :
    Signed (!odd) ((joint K b).eval (root h.stable odd (early i) i)) := by
  have he := joint_root h odd (early i) i
  rwa [show ((!early i) == (odd == early i)) = (!odd) by
    cases odd <;> cases early i <;> decide] at he

theorem joint_last (odd : Bool) (i : Fin 4) :
    Signed odd ((joint K b).eval (root h.stable odd (!early i) i)) := by
  have he := joint_root h odd (!early i) i
  rwa [show ((!!early i) == (odd == early i)) = odd by
    cases odd <;> cases early i <;> decide] at he

include h in
theorem side_ne (odd v : Bool) : side K b odd v ≠ 0 := by
  intro he
  apply (side_root h odd v true 0).ne
  rw [he,eval_zero]

include h in
theorem joint_ne : joint K b ≠ 0 := by
  intro he
  apply (joint_first h false 0).ne
  rw [he,eval_zero]

end SPR.N9.Bands

