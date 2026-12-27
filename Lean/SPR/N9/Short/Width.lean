import SPR.N9.DoubleFour.Schema
import SPR.N9.Short.Gain

/-!
# One terminal weak root with a constant leading factor
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio Gain DoubleFour

noncomputable section

variable (L : Layout 5)


def geometry : SPR.N8.Horizontal.Layout :=
  ⟨L.a,L.b,L.u,L.v,L.x,L.y,L.r,L.c,L.s,L.d,L.h,L.j,L.l,L.α,L.β,L.γ,L.ζ,L.i,L.k,L.n,
    L.rp,L.ra,L.aα,L.αb,L.bc,L.cu,L.ui,L.iβ,L.βv,L.vs,L.sd,L.dh,L.hx,L.xγ,L.γy,
    L.yj,L.jl,L.vk,L.kx,L.γn,L.nζ,L.jζ.le,L.dγ.le,L.nl.le⟩

def width44 : Width :=
  ⟨L.W,0,L.intercept,L.W_degree,L.valid.widths true,L.valid.pos true,
    le_rfl,L.intercept_pos⟩

def extra44 (t : ℝ) := 1/(L.j-t)

theorem extra44_pos : 0 < L.extra44 L.u :=
  one_div_pos.mpr (sub_pos.mpr (L.uv.trans (L.vγ.trans L.γj)))

theorem extra44_lt : L.extra44 L.u < 2/(L.y-L.u) := by
  have hu := L.uv.trans (L.vx₅.trans L.xy₅)
  have hi := sub_pos.mpr hu
  exact (one_div_lt_one_div_of_lt hi (sub_lt_sub_right L.yj L.u)).trans
    (div_lt_div_of_pos_right (by norm_num) hi)

theorem extra44_mono : L.extra44 L.u ≤ L.extra44 L.v :=
  one_div_le_one_div_of_le (sub_pos.mpr (L.vγ.trans L.γj)) (sub_le_sub_left L.uv.le _)

end
end SPR.N9.Short.Layout

