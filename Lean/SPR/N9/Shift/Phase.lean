import SPR.N9.Shift.Data

/-!
# True and reference levels before choosing a direction

Parity is read from the integer level. In particular a missing first
or last position is never passed to a comparison with a true root.
-/

namespace SPR.N9.Shift

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Ratio

variable {K : Box 9} {b f : ℝ[X]} {d : Pattern} {R : Realization K b d}
  {r : ℕ} {up : Bool}

theorem level_order (hs : K.Stable) (e u v t : Bool) (i j : Fin 4)
    (h : level e i < level v j) :
    root hs e u i < root hs v t j := by
  unfold level at h
  cases e <;> cases v <;> simp only [Bool.toNat_false,Bool.toNat_true] at h
  · exact separate hs false u t (by omega)
  · exact before_odd hs u t (by omega)
  · exact before_even hs u t (by omega)
  exact separate hs true u t (by omega)

theorem even_zero (R : Realization K b d) (i : ℕ)
    (hi : i < b.natDegree) (he : i % 2 = 1) :
    (evenAxis b).eval (R.w i) = 0 := by
  have h := R.w_even (i/2) (by omega)
  rwa [show 2 * (i/2) + 1 = i by omega] at h

theorem odd_zero (R : Realization K b d) (i : ℕ)
    (hp : 0 < i) (hi : i < b.natDegree) (he : i % 2 = 0) :
    (oddAxis b).eval (R.w i) = 0 := by
  have h := R.w_odd (i/2-1) (by omega)
  rwa [show 2 * (i/2-1+1) = i by omega] at h

theorem opposite (R : Realization K b d) (e : Bool) (i : ℕ)
    (hp : 0 < i) (hi : i < b.natDegree) (he : i % 2 = e.toNat) :
    (block b (!e)).eval (R.w i) = 0 := by
  cases e
  · change (X * oddAxis b).eval (R.w i) = 0
    rw [eval_mul,odd_zero R i hp hi he,mul_zero]
  exact even_zero R i hi he

theorem odd_sign (a : Mark R r up) : Signed (!(choice true r)) ((oddAxis b).eval a.x) := by
  have h := a.sign true
  change Signed _ ((X * oddAxis b).eval a.x) at h
  rw [eval_mul,eval_X] at h
  have hp := a.pos
  cases hq : choice true r <;> rw [hq] at h
  · exact pos_of_mul_pos_right h hp.le
  exact neg_of_mul_neg_right h hp.le

end SPR.N9.Shift

