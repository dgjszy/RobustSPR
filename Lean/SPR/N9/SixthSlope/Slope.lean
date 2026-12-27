import SPR.N9.SixthSlope.Contact

/-!
# The strengthened slope inequality including the final positive node
-/
namespace SPR.N9.LastSeven.Face
noncomputable section

open Polynomial SPR.General SPR.General.RadiusBound Bands Normal Limit
open scoped Topology
open Ratio
variable (M : Face)

theorem sixth_slope :
    1/(M.g-M.d) < 2/(M.g-M.v)+2/(M.g-M.f)+1/(M.g-M.a)+
      1/(M.j-M.g)-1/(M.q-M.g) := by
  obtain ⟨R,h⟩ := M.obtain_quad
  have hc := one_div_le_one_div_of_le (sub_pos.mpr M.cg)
    (sub_le_sub_left (min_le_left M.c M.ξ) M.g)
  have hz := one_div_lt_one_div_of_lt (sub_pos.mpr M.gq) (sub_lt_sub_right M.qz M.g)
  have hw : 0 ≤ M.Dₒ.derivative.eval M.g/M.Dₒ.eval M.g := M.width_rate true
  change 1/(M.g-M.low) ≤ 1/(M.g-M.c) at hc
  rw [show 2/(M.g-M.v) = 2*(1/(M.g-M.v)) by ring,
    show 2/(M.g-M.f) = 2*(1/(M.g-M.f)) by ring]
  linarith only [M.log_slope h,slope_lt h M.lowg M.gl,hc,hz,hw]

end
end SPR.N9.LastSeven.Face
