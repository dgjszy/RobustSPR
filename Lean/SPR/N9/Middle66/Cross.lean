import SPR.N9.Late66.System

/-!
# Read the same rising cubic at h and at the actual first pin
-/
namespace SPR.N9.Middle66
noncomputable section

open Polynomial Bands Ratio Normal Quartet Twin66
open SPR.N8.Fourth (Rate)
open SPR.N8.Tail56 (mean)
variable {L : Frame} {I : Plot L} {P : Bridge I} {K : Remainder P}
open Late66 Twin66.Gaps
variable (T : Marked L) (I : Plot L)

theorem at_m : I.b T.m < I.err T.m/L.U T.m := by
  have hm := L.yh.trans T.hm
  have hu := L.late (L.vy.trans hm)
  have hh : 0 < L.H₁.eval T.m := L.ok.third true true
    (L.Av.trans (L.vy.trans hm)) T.inside.2
  rw [I.err_eq,Plot.B] at hh
  exact (lt_div_iff₀ hu).mpr (sub_pos.mp hh)

theorem late_cap {x : ℝ} (hx : L.y < x) (hh : x < L.p) :
    I.err x/L.U x < (x-L.x)/(L.p-L.x)*I.b L.p := by
  have h := L.hp
  rw [I.err_eq] at h
  have hy := L.xy.trans hx
  have ht := div_pos (sub_pos.mpr hy) (sub_pos.mpr (hy.trans hh))
  exact (SPR.N8.Five.growth I.R hx hh).trans (mul_lt_mul_of_pos_left
    ((div_lt_iff₀ (L.late L.vp)).mpr (sub_neg.mp h)) ht)

theorem at_h : I.A L.h/L.U L.h < (L.h-L.x)/(L.p-L.x)*I.b L.p := by
  have hh : 0 < L.H.eval L.h := L.ok.third true false (L.By.trans L.yh) (L.hm.trans_le L.mN)
  apply lt_trans _ (late_cap I L.yh (L.hm.trans L.mp))
  exact div_lt_div_of_pos_right (lt_add_of_pos_left _ hh) (L.late (L.vy.trans L.yh))

theorem scale_b :
    let G := T.distances I
    G.i*I.b T.m = G.a*(G.M-G.ω)*(1-G.q*G.M) := by
  have hw := sub_pos.mpr (L.vp.trans I.pW)
  have hz := sub_pos.mpr (L.vp.trans I.pZ)
  simp only [Marked.distances,Gaps.a,Plot.b]
  field_simp
  ring

theorem ratio_m :
    let G := T.distances I
    (G.M-G.ω)*(1-G.q*G.M)*(1-G.X) < (G.M-G.X)*(1-G.ω)*(1-G.q) := by
  let G := T.distances I
  have h := (at_m T I).trans (late_cap I (L.yh.trans T.hm) T.mp)
  have hx : L.p-L.x = 1-G.X := by
    change L.p-L.x = 1-(L.x-L.v)
    linarith only [T.unit]
  have hy : T.m-L.x = G.M-G.X := by
    change _ = (T.m-L.v)-(L.x-L.v)
    ring
  have hh := mul_lt_mul_of_pos_left h G.ip
  rw [←mul_left_comm,scale_b T I,bprice T I,hx,hy] at hh
  have hp : 0 < 1-G.X := sub_pos.mpr (G.xy.trans G.y1)
  rw [div_mul_eq_mul_div,lt_div_iff₀ hp] at hh
  apply lt_of_mul_lt_mul_left _ G.ap.le
  simp only [Gaps.R] at hh
  linarith only [hh]

end
end SPR.N9.Middle66
