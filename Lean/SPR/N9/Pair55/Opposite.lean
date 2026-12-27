import SPR.N9.Pair55.Cross
import SPR.N9.Crown.Read

/-!
# Opposite growth from the four cuts and the common pair of axis readings
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal SPR.N8.Head

noncomputable section

variable (L : Layout 5)


/-- The other spectrum supplies the whole price for the two end factors. -/
theorem late_five :
    growth L.c L.d L.Q < 2 * (step L.c L.d L.u + step L.c L.d L.v) +
      step L.c L.d L.r + step L.c L.d L.l + step L.c L.d L.ζ := by
  have hq := L.joint true
  have hr := L.joint false
  have hs := step_middle (L.cu.trans L.uv) L.vs L.sd
  have hb := step_middle L.cu (L.ui.trans L.iβ) (L.βv.trans L.vd)
  have hh := step_right L.cd L.dh L.hx
  have hg := step_right L.cd L.dγ L.γy
  have hp := step_left L.cd L.αb L.bc
  have hl := step_left L.cd L.ra L.ac
  have ha := step_pos L.cd L.ac
  have hn := step_neg L.cd L.dl
  have hf := step_neg L.cd L.dζ
  change growth L.c L.d L.Q = _ at hq
  change growth L.c L.d L.R = _ at hr
  linarith only [hq,hr,hs,hb,hh,hg,hp,hl,ha,hn,hf,L.floor_four]

namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem falling_five :
    value p L.r L.l L.ζ L.d < value p L.r L.l L.ζ L.c := by
  have hu : 0 < L.Q.eval L.c := L.pos_c true
  have hv : 0 < L.Q.eval L.d := L.pos_d true
  have hd := L.rc.trans L.cd
  rw [← Real.log_lt_log_iff (h.positive_five hd L.dl L.dζ hv)
    (h.positive_five L.rc L.cl L.cζ hu)]
  have he := L.late_five
  unfold growth step changeLog at he
  rw [h.log_at L.rc L.cl L.cζ L.cu.ne (L.cu.trans L.uv).ne hu,
    h.log_at hd L.dl L.dζ (L.uv.trans L.vd).ne' L.vd.ne' hv] at he
  linarith only [he]

end Residual


end
end SPR.N9.Crown.Layout


