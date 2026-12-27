import SPR.N9.Middle66.Cross

/-!
# Two constraints surviving every degeneration of the coefficient faces
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

theorem qm :
    let G := T.distances I
    G.q*G.M < G.ω := by
  let G := T.distances I
  have hh : 0 < 1-G.X := sub_pos.mpr (G.xy.trans G.y1)
  have hm := sub_pos.mpr G.mp
  change G.q*G.M < G.ω
  by_contra! h
  have hs := mul_nonneg (sub_nonneg.mpr h) (mul_pos hh hm).le
  have hz := mul_pos (mul_pos G.xp (sub_pos.mpr G.q1)) (mul_pos (sub_pos.mpr G.op) hm)
  linarith only [ratio_m T I,hs,hz]

theorem scale_h :
    let G := T.distances I
    G.i*(I.A L.h/L.U L.h) =
      (G.H-G.X)*((G.H+G.b)/(G.H+G.d))*G.δ*(1-G.i*G.H) := by
  have hw := sub_pos.mpr (L.vp.trans I.pW)
  have hh := L.vy.trans L.yh
  have hu := sub_pos.mpr (L.uv.trans hh)
  have hv := sub_pos.mpr hh
  simp only [Marked.distances,Plot.A,Plot.a,Frame.V,Frame.U,Gaps.δ]
  rw [show L.h-L.v+(L.v-L.u) = L.h-L.u by ring]
  field_simp
  ring

theorem anchor :
    let G := T.distances I
    (1-G.X)*G.δ*(1-G.i*G.H) < (G.a-G.R)*(1-G.q) := by
  let G := T.distances I
  have hx : L.p-L.x = 1-G.X := by
    change L.p-L.x = 1-(L.x-L.v)
    linarith only [T.unit]
  have hy : L.h-L.x = G.H-G.X := by
    change _ = (L.h-L.v)-(L.x-L.v)
    ring
  have h := mul_lt_mul_of_pos_left (at_h I) G.ip
  rw [mul_left_comm,scale_h T I,bprice T I,hx,hy] at h
  have ht := sub_pos.mpr (G.xy.trans G.yh)
  have hp : 0 < 1-G.X := sub_pos.mpr (G.xy.trans G.y1)
  rw [div_mul_eq_mul_div,lt_div_iff₀ hp] at h
  have hd : 0 < G.δ := sub_pos.mpr ((div_lt_one G.hp).mpr G.yh)
  have hs := sub_pos.mpr ((mul_lt_of_lt_one_right G.ip G.h1).trans (G.iq.trans G.q1))
  have hb : 1 < (G.H+G.b)/(G.H+G.d) :=
    (one_lt_div (add_pos G.hp G.dp)).mpr (add_lt_add_right G.db G.H)
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [h,mul_lt_mul_of_pos_left hb (mul_pos (mul_pos ht hp) (mul_pos hd hs))]

end
end SPR.N9.Middle66
