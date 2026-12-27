import SPR.N8.QuarticCost.Width
import SPR.N8.Triple.Gross

/-!
# The spectral reading at the late interpolation root
-/

namespace SPR.N8.QuarticCost

open Polynomial

noncomputable section

open Triple Five Five.Interp Five.Coordinates

variable {B : Data} {I : Interp B} {P : Project I} (R : Coordinates P)

theorem value :
    B.q I.Ω = B.U I.Ω * B.V I.Ω * ((I.Ω - R.f) * (I.Ω - R.g)) * ((R.k - I.Ω) * (R.n - I.Ω)) := by
  have h := P.two I.Ω
  rw [Interp.A₁,R.eq] at h
  rw [Data.q,B.odd]
  linear_combination B.U I.Ω*h

theorem factors :
    B.U I.Ω * B.V I.Ω * ((I.Ω - R.f) * (I.Ω - R.g)) ≤
      (I.Ω - B.r) * (I.Ω - B.s) * (I.Ω - B.v) ^ 2 * (I.Ω * I.Ω) := by
  have hr := B.ra.trans (B.ax.trans (B.xy.trans I.yo))
  have hs := B.sv.trans I.vo
  have hu := B.uv.trans I.vo
  have h₀ := I.po
  have h₁ := sub_pos.mpr hr
  have h₂ := sub_pos.mpr hs
  have h₃ := sub_pos.mpr I.vo
  have h₄ := sub_pos.mpr hu
  have h₅ := sub_pos.mpr (B.xy.trans I.yo)
  have h₆ := sub_pos.mpr I.yo
  have h₇ := sub_pos.mpr (R.fv.trans I.vo)
  have h₈ := sub_pos.mpr (R.gv.trans I.vo)
  rw [Layout.U,Layout.V,sq]
  gcongr <;> linarith only [B.ra,B.au,B.sv,B.vx,B.xy,R.pf,B.τp,R.tg]

end
end SPR.N8.QuarticCost
