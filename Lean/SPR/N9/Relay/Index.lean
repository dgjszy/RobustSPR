import SPR.N9.Relay.Rows
import SPR.N9.Relay.Compare

/-!
# The four increases seen from the first weak root
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Normal Fall Bands Ratio

namespace Rows

variable (T : Rows)


theorem rp : 0 < T.r := T.F.rp
theorem cp : 0 < T.c := T.rp.trans T.F.rc
theorem sp : 0 < T.s := T.rp.trans T.F.rs
theorem dp : 0 < T.d := T.vp.trans T.F.vd
theorem hp : 0 < T.h := T.vp.trans T.F.vh
theorem jp' : 0 < T.j := T.yp'.trans T.yj
theorem lp' : 0 < T.l := T.jp'.trans T.F.jl
theorem zp : 0 < T.z := T.qp.trans T.qz

theorem rb : T.r < T.b := T.F.ra.trans T.ab
theorem ru : T.r < T.u := T.rb.trans T.bu
theorem rd : T.r < T.d := T.F.rv.trans T.F.vd
theorem rh : T.r < T.h := T.F.rv.trans T.F.vh
theorem rw' : T.r < T.w := T.rh.trans T.F.hw
theorem ry : T.r < T.y := T.rw'.trans T.wy
theorem rj : T.r < T.j := T.ry.trans T.yj
theorem rl : T.r < T.l := T.rj.trans T.F.jl
theorem rp' : T.r < T.p := T.rj.trans T.jp
theorem rq : T.r < T.q := T.rp'.trans T.pq
theorem rz : T.r < T.z := T.rq.trans T.qz

def cells : Positions where
  a := T.r/T.q
  b := T.r/T.p
  j := T.r/T.j
  u := T.r/T.y
  v := T.r/T.w
  w := T.r/T.v
  y := T.r/T.u
  p := T.r/T.b
  q := T.r/T.a
  ap := div_pos T.rp T.qp
  ab := div_lt_div_of_pos_left T.rp T.pp T.pq
  bj := div_lt_div_of_pos_left T.rp T.jp' T.jp
  ju := div_lt_div_of_pos_left T.rp T.yp' T.yj
  uv := div_lt_div_of_pos_left T.rp T.wp T.wy
  vw := div_lt_div_of_pos_left T.rp T.vp T.vw
  wy := div_lt_div_of_pos_left T.rp T.up T.uv
  yp := div_lt_div_of_pos_left T.rp T.bp T.bu
  pq := div_lt_div_of_pos_left T.rp T.ap T.ab
  end_lt := (div_lt_one T.ap).mpr T.F.ra

def U := V (T.r/T.c) (T.r/T.d) (T.r/T.j) (T.r/T.z)
def rate := 1+T.r/T.s+T.r/T.h+T.r/T.l

theorem U_pos : 0 < T.U :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr ((div_lt_one T.cp).mpr T.F.rc))
    (sub_pos.mpr ((div_lt_one T.dp).mpr T.rd))) (sub_pos.mpr ((div_lt_one T.jp').mpr T.rj)))
    (sub_pos.mpr ((div_lt_one T.zp).mpr T.rz))

end Rows

end
end SPR.N9.Relay

