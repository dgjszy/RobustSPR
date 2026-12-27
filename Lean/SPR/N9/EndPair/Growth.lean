import SPR.N9.EndPair.Area

/-!
# Pair five increasing factors with one far factor
-/
namespace SPR.N9.EndPair
noncomputable section

/-- Relative increase at two positive readings. -/
structure Growth (a b c d : ℝ) : Prop where
  ap : 0 < a
  bp : 0 < b
  cp : 0 < c
  dp : 0 < d
  bound : b*c ≤ d*a

namespace Growth
variable {a b c d x y p q e f g h : ℝ}

theorem up (xy : x ≤ y) (yp : y < p) (pq : p < q) :
    Growth (p-x) (q-x) (p-y) (q-y) :=
  ⟨sub_pos.mpr (xy.trans_lt yp), sub_pos.mpr (xy.trans_lt (yp.trans pq)),
   sub_pos.mpr yp, sub_pos.mpr (yp.trans pq),by
   linarith only [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr pq.le)]⟩

theorem far (xy : x ≤ y) (qx : q < x) (pq : p < q) :
    Growth (x-p) (x-q) (y-p) (y-q) :=
  ⟨sub_pos.mpr (pq.trans qx),sub_pos.mpr qx,sub_pos.mpr ((pq.trans qx).trans_le xy),
    sub_pos.mpr (qx.trans_le xy),by
    linarith only [mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr pq.le)]⟩

theorem scale (ha : 0 < a) (hb : 0 < b) : Growth a a b b :=
  ⟨ha,ha,hb,hb,le_of_eq (mul_comm ..)⟩

theorem mul (H : Growth a b c d) (K : Growth e f g h) : Growth (a*e) (b*f) (c*g) (d*h) :=
  ⟨mul_pos H.ap K.ap,mul_pos H.bp K.bp,mul_pos H.cp K.cp,mul_pos H.dp K.dp,by
    rw [mul_mul_mul_comm,mul_mul_mul_comm d]
    exact mul_le_mul H.bound K.bound (mul_pos K.bp K.cp).le (mul_pos H.dp H.ap).le⟩

theorem extract (H : Growth a b c d) (hx : 0 < x) (hy : 0 < y)
    (hp : a*e = c*x) (hq : b*f = d*y) : y*e ≤ x*f := by
  apply le_of_mul_le_mul_left _ (mul_pos H.ap H.bp)
  calc
    _ = b*c*(x*y) := by linear_combination b*y * hp
    _ ≤ d*a*(x*y) := mul_le_mul_of_nonneg_right H.bound (mul_pos hx hy).le
    _ = _ := by linear_combination -a*x * hq

end Growth

end
end SPR.N9.EndPair
