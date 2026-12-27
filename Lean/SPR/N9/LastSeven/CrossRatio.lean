import SPR.N9.LastSeven.Axes

/-!
# Multiplying two readings with positive denominators
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
variable (M : Face)

/-- Order of the two ratios stored without quotients. -/
structure Desc (a b c d : ℝ) : Prop where
  left : 0 < a
  right : 0 < b
  den : 0 < c
  den' : 0 < d
  gt : b*c < a*d

namespace Desc

variable {a b c d e f g h x y : ℝ}

theorem mul (v : Desc a b c d) (w : Desc e f g h) :
    Desc (a*e) (b*f) (c*g) (d*h) := by
  refine ⟨mul_pos v.left w.left,mul_pos v.right w.right,
    mul_pos v.den w.den,mul_pos v.den' w.den',?_⟩
  rw [mul_mul_mul_comm,mul_mul_mul_comm a]
  exact mul_lt_mul_of_pos v.gt w.gt (mul_pos v.right v.den) (mul_pos w.left w.den')

theorem future (h : x < y) (k : y < a) (l : a < c) :
    Desc (a-x) (a-y) (c-x) (c-y) := by
  refine ⟨sub_pos.mpr (h.trans k),sub_pos.mpr k,
    sub_pos.mpr (h.trans (k.trans l)),sub_pos.mpr (k.trans l),?_⟩
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr l)]

theorem cross (h : x < a) (k : a < c) (l : c < y) :
    Desc (c-x) (y-c) (a-x) (y-a) := by
  refine ⟨sub_pos.mpr (h.trans k),sub_pos.mpr l,
    sub_pos.mpr h,sub_pos.mpr (k.trans l),?_⟩
  linarith only [mul_pos (sub_pos.mpr k) (sub_pos.mpr (h.trans (k.trans l)))]

theorem recover {p q u v A B : ℝ} (w : Desc a b c d)
    (h : 0 < A) (k : 0 < B) (hv : 0 < v) (hu : 0 < u)
    (hx : A*p*c = B*u*a) (hy : A*q*d = B*v*b) : u*q < v*p := by
  apply lt_of_mul_lt_mul_left _ (mul_pos (mul_pos h w.den) w.den').le
  linarith only [congrArg (fun t ↦ v*d*t) hx,congrArg (fun t ↦ u*c*t) hy,
    mul_lt_mul_of_pos_left w.gt (mul_pos (mul_pos k hu) hv)]

end Desc

end
end SPR.N9.LastSeven.Face
