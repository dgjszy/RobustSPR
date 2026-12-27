import SPR.N9.DoubleFour.Schema
import SPR.N9.Gain.Amplify

/-!
# The affine factor and both last roots in a regular nonic chart
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Gain DoubleFour

noncomputable section

variable (L : Layout 5)


def geometry : SPR.N8.Horizontal.Layout :=
  ⟨L.a,L.b,L.u,L.v,L.x,L.y,L.r,L.c,L.s,L.d,L.h,L.j,L.l,L.α,L.β,L.γ,L.ζ,L.i,L.k,L.n,
    L.rp,L.ra,L.aα,L.αb,L.bc,L.cu,L.ui,L.iβ,L.βv,L.vs,L.sd,L.dh,L.hx,L.xγ,L.γy,
    L.yj,L.jl,L.vk,L.kx,L.γn,L.nζ,L.jζ.le,L.dγ.le,L.nl.le⟩

def width44 : Width :=
  ⟨L.W,L.lower,L.intercept,L.W_degree,L.valid.widths true,L.valid.pos true,
    L.lower_pos.le,L.intercept_pos⟩

def extra44 (t : ℝ) := 1/(L.j-t) + 1/(L.z-t)

theorem extra44_pos : 0 < L.extra44 L.u :=
  add_pos (one_div_pos.mpr (sub_pos.mpr (L.uv.trans (L.vγ.trans L.γj))))
    (one_div_pos.mpr (sub_pos.mpr (L.uv.trans (L.vγ.trans (L.γj.trans L.cz₅)))))

theorem extra44_lt : L.extra44 L.u < 2/(L.y-L.u) := by
  have hu := L.uv.trans (L.vx₅.trans L.xy₅)
  have hi := sub_pos.mpr hu
  have h₁ := one_div_lt_one_div_of_lt hi (sub_lt_sub_right L.yj L.u)
  have h₂ := one_div_lt_one_div_of_lt hi (sub_lt_sub_right (L.yj.trans L.cz₅) L.u)
  rw [extra44,show (2:ℝ)=1+1 by norm_num,add_div]
  exact add_lt_add h₁ h₂

theorem extra44_mono : L.extra44 L.u ≤ L.extra44 L.v := by
  have hj := L.vγ.trans L.γj
  exact add_le_add (one_div_le_one_div_of_le (sub_pos.mpr hj) (sub_le_sub_left L.uv.le _))
    (one_div_le_one_div_of_le (sub_pos.mpr (hj.trans L.cz₅)) (sub_le_sub_left L.uv.le _))


end
end SPR.N9.Crown.Layout


