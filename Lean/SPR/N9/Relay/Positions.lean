import SPR.N9.Relay.Scalar

/-!
# The scaled inverse positions and the unused third root
-/

namespace SPR.N9.Relay

noncomputable section


/-- Sorted inverse distances. The four comparisons are a to u, b to v, w to p and y to q. -/
structure Positions where
  a : ℝ
  b : ℝ
  j : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  y : ℝ
  p : ℝ
  q : ℝ
  ap : 0 < a
  ab : a < b
  bj : b < j
  ju : j < u
  uv : u < v
  vw : v < w
  wy : w < y
  yp : y < p
  pq : p < q
  end_lt : q < 1

namespace Positions

variable (T : Positions)

def H := (1-T.a)*(1-T.j)*(1-T.w)*(1-T.y)^2
def early := V T.a T.b T.w T.y
def late := V T.u T.v T.p T.q
def earlySum := S T.a T.b T.w T.y
def lateSum := S T.u T.v T.p T.q
def earlyProd := W T.a T.b T.w T.y
def lateProd := W T.u T.v T.p T.q

theorem pos_b : 0 < T.b := T.ap.trans T.ab
theorem pos_j : 0 < T.j := T.pos_b.trans T.bj
theorem pos_u : 0 < T.u := T.pos_j.trans T.ju
theorem pos_v : 0 < T.v := T.pos_u.trans T.uv
theorem pos_w : 0 < T.w := T.pos_v.trans T.vw
theorem pos_y : 0 < T.y := T.pos_w.trans T.wy
theorem pos_p : 0 < T.p := T.pos_y.trans T.yp
theorem pos_q : 0 < T.q := T.pos_p.trans T.pq
theorem q1 : T.q < 1 := T.end_lt
theorem q0 : 0 < 1 - T.q := sub_pos.mpr T.q1
theorem p1 : T.p < 1 := T.pq.trans T.q1
theorem p0 : 0 < 1 - T.p := sub_pos.mpr T.p1
theorem y1 : T.y < 1 := T.yp.trans T.p1
theorem y0 : 0 < 1 - T.y := sub_pos.mpr T.y1
theorem w1 : T.w < 1 := T.wy.trans T.y1
theorem w0 : 0 < 1 - T.w := sub_pos.mpr T.w1
theorem v1 : T.v < 1 := T.vw.trans T.w1
theorem v0 : 0 < 1 - T.v := sub_pos.mpr T.v1
theorem u1 : T.u < 1 := T.uv.trans T.v1
theorem u0 : 0 < 1 - T.u := sub_pos.mpr T.u1
theorem j1 : T.j < 1 := T.ju.trans T.u1
theorem j0 : 0 < 1 - T.j := sub_pos.mpr T.j1
theorem b1 : T.b < 1 := T.bj.trans T.j1
theorem b0 : 0 < 1 - T.b := sub_pos.mpr T.b1
theorem a1 : T.a < 1 := T.ab.trans T.b1
theorem a0 : 0 < 1 - T.a := sub_pos.mpr T.a1

theorem au : T.a < T.u := (T.ab.trans T.bj).trans T.ju
theorem bv : T.b < T.v := (T.bj.trans T.ju).trans T.uv
theorem wp : T.w < T.p := T.wy.trans T.yp
theorem yq : T.y < T.q := T.yp.trans T.pq

theorem early_pos : 0 < T.earlyProd :=
  mul_pos (mul_pos (mul_pos T.ap T.pos_b) T.pos_w) T.pos_y

theorem late_pos : 0 < T.lateProd :=
  mul_pos (mul_pos (mul_pos T.pos_u T.pos_v) T.pos_p) T.pos_q

theorem prod_lt : T.earlyProd < T.lateProd := by
  unfold earlyProd lateProd W
  have := T.ap
  have := T.pos_b
  have := T.pos_w
  have := T.pos_y
  have := T.pos_u
  have := T.pos_v
  have := T.pos_p
  gcongr
  · exact T.au
  · exact T.bv
  · exact T.wp
  exact T.yq

theorem sum_lt : T.earlySum < T.lateSum :=
  add_lt_add (add_lt_add (add_lt_add T.au T.bv) T.wp) T.yq

end Positions

end
end SPR.N9.Relay

