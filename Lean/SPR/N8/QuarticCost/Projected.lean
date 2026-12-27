import SPR.N8.QuarticCost.Width
import SPR.N8.Triple.Gross

/-!
# The spectral reading at the first late projected root
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple Five Five.Interp Five.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem costK (A : Upper B) (hl : R.k < B.l) :
    e B * (B.l - R.k) * R.k ≤ B.γ * I.ω * I.ζ * (R.k - I.Ω) := by
  have hj := (Tail56.brackets R).1
  have hh := B.hj.trans hj
  have hv := B.vj.trans hj
  have hu := B.uv.trans hv
  have hd := B.dj.trans hj
  have hc := B.cd.trans hd
  have hs := B.sv.trans hv
  have hr := B.ra.trans (B.ac.trans hc)
  have he := P.two R.k
  rw [Interp.A₁,R.eq] at he
  have hz : B.q R.k = B.γ*I.ω*I.ζ*(R.k-I.Ω)*
      ((R.k-B.c)*(R.k-B.d)*(R.k-B.j)*R.k*((R.k-B.u)*(R.k-B.v))) := by
    rw [Data.q,B.odd]
    simp only [sub_self,mul_zero,Layout.T] at he
    have h₀ := congrArg (fun a : ℝ => B.U R.k*a) he
    dsimp only at h₀
    unfold Layout.U at *
    linarith only [h₀]
  have hk := B.pj.trans hj
  have ha : (R.k-B.c)*(R.k-B.d)*(R.k-B.j)*R.k*((R.k-B.u)*(R.k-B.v))*R.k ≤
      weight B R.k := by
    have h₁ := sub_pos.mpr hr
    have h₂ := sub_pos.mpr hs
    have h₃ := sub_pos.mpr hh
    have h₄ := sub_pos.mpr hd
    have h₅ := sub_pos.mpr hj
    have h₆ := sub_pos.mpr hu
    have h₇ := sub_pos.mpr hv
    rw [show weight B R.k =
        (R.k-B.r)*(R.k-B.s)*(R.k-B.h)*R.k*(R.k*R.k)*R.k by unfold weight; ring]
    gcongr <;> linarith only [B.ra,B.ac,B.sv,B.vd,B.hj,B.upos,B.vpos]
  have hb := mul_nonneg (mul_pos (mul_pos B.gp I.wp) I.zp).le (sub_nonneg.mpr R.ok)
  have hi := mul_le_mul_of_nonneg_left ha hb
  apply le_of_mul_le_mul_left _ (wp hh)
  have ho := mul_le_mul_of_nonneg_right ((cost A hh hl).trans_eq hz) hk.le
  linarith only [hi,ho]

end
end SPR.N8.QuarticCost
