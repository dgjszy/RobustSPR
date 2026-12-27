import SPR.N9.Return.Frame
import SPR.N9.Return.Pair

/-!
# Two readings of the upper odd corner and the root product
-/

namespace SPR.N9.Return

noncomputable section

open Polynomial Normal Ratio Bands

namespace Frame

variable (F : Frame)

theorem Ly : F.L < F.y := F.LN.trans (F.Nl.trans F.ly)
theorem jy : F.j < F.y := F.jl.trans F.ly
theorem ym : F.y < F.m := F.yn.trans (F.nW.trans F.Wm)
theorem jp : 0 < F.j := F.rp.trans (F.rc.trans (F.cs.trans (F.sd.trans (F.dh.trans F.hj))))
theorem Lp : 0 < F.L := F.αp.trans (F.αη.trans (F.ηξ.trans (F.ξi.trans
  (F.iA.trans (F.AB.trans (F.Bk.trans F.kL))))))
theorem ry : F.r < F.y := F.rc.trans (F.cs.trans (F.sd.trans (F.dh.trans (F.hj.trans F.jy))))

theorem cap : F.L * F.o < F.N * F.W := by
  have ha := F.αp.trans F.αη
  have hb := F.ηξ.trans (F.ξi.trans (F.iA.trans F.AB))
  have hn := F.Bk.trans (F.kL.trans F.LN)
  have hw := F.Nl.trans (F.ly.trans (F.yn.trans F.nW))
  have hi := F.valid.width_mono true ha hb.le
  have hj := chord_zero (F.valid.widths true) ha hb
  refine late_pair ha F.ηξ (F.ξi.trans F.iA) F.AB hn hw ?_ ?_
  · simp only [η,B,Data.W,eval_sub,F.valid.root,F.valid.edge_eval,F.monic,one_mul] at hi
    simpa using hi
  simp only [η,B,Data.W,eval_sub,F.valid.root,F.valid.edge_eval,F.monic,one_mul] at hj
  simpa using hj

theorem span : F.y * F.m < F.j * F.z := by
  have he := F.early.balance F.late F.valid false true (by decide) (by decide)
  rw [F.early.edge_growth _ F.valid false false (by decide),
    F.early.edge_growth _ F.valid true true (by decide),
    F.early.weak_growth _ F.valid false,F.early.weak_growth _ F.valid true] at he
  have hi := F.iA.trans (F.AB.trans (F.Bk.trans (F.kL.trans F.Ly)))
  have hh := F.hj.trans F.jy
  have hs := F.sd.trans (F.dh.trans hh)
  have ha := F.αη.trans (F.ηξ.trans (F.ξi.trans hi))
  apply (straddle F.jp F.jy F.ym F.mz).mp
  linarith! only [he,step_left F.ym F.rp F.ry,step_left F.ym F.αp ha,step_left F.ym F.cs hs,
    step_left F.ym F.ξi hi,step_left F.ym F.dk (F.kL.trans F.Ly),step_left F.ym F.Ah hh,
    step_left F.ym F.Nl F.ly,step_middle F.yn F.nW F.Wm]

theorem costly : F.L * F.o < F.y * F.m :=
  F.cap.trans ((mul_lt_mul_of_pos_right (F.Nl.trans F.ly) (F.early.pos.trans
    (F.yn.trans F.nW))).trans (mul_lt_mul_of_pos_left F.Wm F.early.pos))

end Frame
end
end SPR.N9.Return

