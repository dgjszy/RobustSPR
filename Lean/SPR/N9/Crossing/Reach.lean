import SPR.N9.Crossing.Layout

/-!
# Remove both moving weak roots before passing to a limit
-/
namespace SPR.N9.Crossing
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology
open Normal Across45
variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

theorem transfer (L : Layout) :
    (L.k-L.x)*(L.p-L.x) < L.x*(L.x-L.v) := by
  have xp := L.vpos.trans L.vx
  have px := L.xy.trans (L.ym.trans L.mp)
  have hu := L.uv.trans L.vd
  have ha : L.d-L.u < L.x := (sub_lt_self _ L.upos).trans L.dx
  have hb := sub_pos.mpr L.vd
  refine lt_trans ?_ (L.reach.trans ?_)
  · exact mul_lt_mul_of_pos_right (sub_lt_sub_left L.dx L.k) (sub_pos.mpr px)
      |>.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left L.dx.le _)
        (sub_nonneg.mpr (L.dx.trans L.xk).le))
  exact (mul_lt_mul_of_pos_right ha hb).trans
    (mul_lt_mul_of_pos_left (sub_lt_sub_right L.dx _) xp)

theorem sample (s : Limit.Sample K) (hs : s.d = word) :
    ((root s.R.ref.stable true false 1)⁻¹ - (s.t 4)⁻¹) * ((s.t 1)⁻¹ - (s.t 4)⁻¹) <
      (s.t 4)⁻¹ * ((s.t 4)⁻¹ - (s.t 5)⁻¹) :=
  transfer (frame s.R hs)

end
end SPR.N9.Crossing
