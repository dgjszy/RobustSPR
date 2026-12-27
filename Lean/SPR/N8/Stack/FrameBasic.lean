import SPR.N8.Stack.Frame

/-!
# Reading the rates and reciprocal positions in the frame
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open Central Twin Middle Chord

namespace Model

variable {A : Central.Data} (B : Model A)

theorem fv : B.frame.V = B.V / B.X := by
  change 1/B.a-1 = _
  rw [B.ae]
  have hx := B.Xp
  have hv := B.vp
  field_simp
  ring

theorem fr : B.frame.R = B.H / B.F := by
  rw [Scale.R,B.fv]
  change B.k^2*(B.V/B.X) = _
  rw [B.ks]
  have hx := B.Xp
  have hv := B.vp
  have hf := B.fp
  field_simp

theorem fq : B.frame.q = B.X / B.F := by
  rw [Scale.q,B.fr]
  change B.X/B.H*(B.H/B.F) = _
  rw [div_mul_div_cancel₀ B.Hp.ne']

theorem fb : B.frame.b = B.b := by
  rw [Scale.b,B.fq,B.be]
  have hx := B.Xp
  have hf := B.fp
  field_simp
  ring

theorem fm : B.frame.m = B.X * B.D₀ / B.area := by
  rw [Scale.m,B.fq]
  change 1-(1-B.a)*(1-B.k^2)/(1+B.X/B.F) = _
  rw [B.ae,B.ks]
  have hx := B.Xp
  have hv := B.vp
  have hf := B.fp
  unfold D₀ area
  field_simp
  ring

theorem fh : B.frame.h = B.h := by
  change 1/(B.X/B.H)-1 = _
  rw [B.Hx]
  have hx := B.Xp
  have hh := B.hp
  field_simp
  ring

theorem fz : B.frame.z = B.X / (B.J - B.X) := by
  change B.H/(B.J-B.X)*(B.X/B.H) = _
  have hi := B.Hp
  have hx := sub_pos.mpr B.xj'
  field_simp

theorem fy : B.frame.y = (B.H - B.X) / (B.J - B.X) := by
  change B.H/(B.J-B.X)*(1-B.X/B.H) = _
  have hi := B.Hp
  have hx := sub_pos.mpr B.xj'
  field_simp

theorem zy : B.frame.z * B.h = B.frame.y := by
  rw [B.fz,B.fy,div_mul_eq_mul_div,B.xh']
  unfold H X
  ring_nf

theorem span (bound : B.area < (B.J - B.H) * B.D₀) :
    B.frame.d * B.frame.s * (1 - B.frame.m) < B.frame.m * (1 - B.frame.d) := by
  rw [← Scale.z,B.fz,B.fm]
  change _ < _*(1-B.H/(B.J-B.X))
  have hx := B.Xp
  have hu := sub_pos.mpr B.xj'
  have hf := B.area_pos
  field_simp
  linarith only [bound]

end Model

end
end SPR.N8.Stack
