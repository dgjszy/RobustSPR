import SPR.N8.Head12.Frame

/-!
# Order relations for the three early readings
-/

namespace SPR.N8.Head12

noncomputable section

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem dt : R.d < R.t := lt_add_of_pos_right _ H.ep
theorem qp : 0 < R.q := H.rp.trans H.rq
theorem ρp : 0 < R.ρ := H.qp.trans H.qρ
theorem dp : 0 < R.d := H.ρp.trans H.ρd
theorem qd : R.q < R.d := H.qρ.trans H.ρd
theorem rρ : R.r < R.ρ := H.rq.trans H.qρ
theorem rc : R.r < R.c := H.rρ.trans H.ρc
theorem qc : R.q < R.c := H.qρ.trans H.ρc
theorem ρπ : R.ρ < R.π := H.ρc.trans H.cπ
theorem qπ : R.q < R.π := H.qρ.trans H.ρπ
theorem ρb : R.ρ < R.b := H.ρπ.trans H.πb
theorem cb : R.c < R.b := H.cπ.trans H.πb
theorem tb : R.t < R.b := H.tπ.trans H.πb
theorem qb : R.q < R.b := H.qρ.trans H.ρb
theorem qt : R.q < R.t := H.qd.trans H.dt
theorem rt : R.r < R.t := H.rq.trans H.qt
theorem rb : R.r < R.b := H.rq.trans H.qb
theorem rs : R.r < R.s := H.rb.trans H.bs
theorem qs : R.q < R.s := H.qb.trans H.bs
theorem πs : R.π < R.s := H.πb.trans H.bs
theorem bi : R.b < R.i := H.bs.trans H.si
theorem ti : R.t < R.i := H.tb.trans H.bi
theorem πi : R.π < R.i := H.πb.trans H.bi
theorem ci : R.c < R.i := H.cπ.trans H.πi
theorem ρi : R.ρ < R.i := H.ρc.trans H.ci
theorem qi : R.q < R.i := H.qρ.trans H.ρi
theorem ri : R.r < R.i := H.rq.trans H.qi
theorem bp : 0 < R.b := H.rp.trans H.rb
theorem sp : 0 < R.s := H.rp.trans H.rs
theorem ip : 0 < R.i := H.rp.trans H.ri
theorem tp : 0 < R.t := H.rp.trans H.rt
theorem cp : 0 < R.c := H.rp.trans H.rc
theorem πp : 0 < R.π := H.qp.trans H.qπ
theorem qe : R.q + R.e < 1 := by
  have h := H.sum
  have ht := H.tπ
  unfold Frame.t at ht
  unfold Frame.i at h
  linarith only [h, ht, H.qρ]

theorem q1 : R.q < 1 := (lt_add_of_pos_right _ H.ep).trans H.qe
theorem e1 : R.e < 1 := (lt_add_of_pos_left _ H.qp).trans H.qe
theorem k1 : 1 < R.k := (lt_add_of_pos_right _ H.ep).trans H.ek
theorem kp : 0 < R.k := one_pos.trans H.k1
theorem hp : 0 < R.h := H.kp.trans H.kh
theorem kn : R.k < R.n := H.kh.trans H.hn
theorem np : 0 < R.n := H.hp.trans H.hn
theorem Yp : 0 < R.Y := H.kp.trans H.kY
theorem eY : R.e < R.Y := H.e1.trans (H.k1.trans H.kY)
theorem ek' : R.e < R.k := H.e1.trans H.k1
theorem en : R.e < R.n := H.ek'.trans H.kn
theorem eh : R.e < R.h := H.ek'.trans H.kh
theorem pp : 0 < R.p := one_pos.trans H.p1
theorem q1' : 0 < 1 - R.q := sub_pos.mpr H.q1
theorem e1' : 0 < 1 - R.e := sub_pos.mpr H.e1
theorem up : 0 < R.u := div_pos H.rp H.qp
theorem u1 : R.u < 1 := (div_lt_one H.qp).mpr H.rq
theorem u1' : 0 < 1 - R.u := sub_pos.mpr H.u1
theorem gp : 0 < R.g := div_pos (sub_pos.mpr H.rc) (sub_pos.mpr H.ri)
theorem g1 : R.g < 1 :=
  (div_lt_one (sub_pos.mpr H.ri)).mpr (sub_lt_sub_right H.ci _)
theorem ωp : 0 < R.ω := div_pos H.ip (add_pos H.tp H.qp)
theorem fp : 0 < R.f :=
  sub_pos.mpr ((div_lt_one (add_pos one_pos H.tp)).mpr
    (H.q1.trans (lt_add_of_pos_right _ H.tp)))
theorem Mp : 0 < R.M := add_pos one_pos (div_pos H.dp (by have := H.dp;positivity))

end Valid

end
end SPR.N8.Head12
