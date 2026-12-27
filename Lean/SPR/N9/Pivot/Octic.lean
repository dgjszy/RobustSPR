import SPR.N9.Pivot.Nodes
import SPR.N9.Packet.Logs
import SPR.N8.Central.Readings

/-!
# The six physical contacts force the octic term to survive
-/

namespace SPR.N9.Pivot

noncomputable section


open Polynomial Ratio SPR.N8 SPR.N8.Central

namespace Edges

variable {L : Layout} {S : ℝ[X]} (h : Edges L S)
include h

open Short.Layout in
theorem lower (he : step L.a L.b 0 + step L.a L.b L.u + step L.a L.b L.v +
    step L.a L.b L.N ≤ growth L.a L.b S) : EarlyBound L S := by
  have hv := L.bu.trans L.uv
  have hn := L.bx.trans (L.xy.trans L.yN)
  unfold EarlyBound
  dsimp only
  rw [gain_exp L.ap L.bp,chord_exp (L.ab.trans L.bu).ne L.bu.ne,
    chord_exp (L.ab.trans hv).ne hv.ne,chord_exp (L.ab.trans hn).ne hn.ne,
    ratio_exp h.sa h.sb]
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [he]

open Short.Layout in
theorem upper : LateBound L S := by
  have hr := L.ra.trans (L.ab.trans L.bx)
  have hi := L.ξb.trans L.bx
  have hl := L.yh.trans L.hl
  unfold LateBound
  dsimp only
  rw [ratio_exp h.sx h.sy,chord_exp hr.ne' (hr.trans L.xy).ne',
    chord_exp L.sx.ne' (L.sx.trans L.xy).ne',chord_exp hi.ne' (hi.trans L.xy).ne',
    chord_exp L.vx.ne' (L.vx.trans L.xy).ne',chord_exp (L.xy.trans hl).ne hl.ne,
    chord_exp (L.xy.trans L.yN).ne L.yN.ne,chord_exp (L.xy.trans L.yn).ne L.yn.ne]
  simp only [← Real.exp_nat_mul,← Real.exp_add,Real.exp_lt_exp]
  push_cast
  exact h.late

theorem top {p : ℝ[X]} (hp : Head.Split S p L.u L.v) : 0 < p.coeff 4 := by
  have he := coeff_eq_zero_of_natDegree_lt (hp.degree.trans_lt (by decide : 4 < 5))
  have H : Body L S p 1 := ⟨one_pos,hp.degree.trans (by decide),he.ge,hp.ray.nonneg,
    fun t ↦ by simpa only [one_mul] using hp.factor t⟩
  exact (H.probe h).quartic he

end Edges

end
end SPR.N9.Pivot

