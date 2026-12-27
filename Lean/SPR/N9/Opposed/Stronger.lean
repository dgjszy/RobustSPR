import SPR.N9.Opposed.Distance

/-!
# Extra price at the first of the two contacts in region four
-/

namespace SPR.N9.Opposed

noncomputable section


open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)


private theorem near_read :
    step L.v L.x L.u = Real.log ((1+L.right L.x)/L.right L.x) := by
  have hd := sub_pos.mpr L.uv
  have hx := sub_pos.mpr L.vx
  rw [step,changeLog,← Real.log_div (sub_pos.mpr (L.uv.trans L.vx)).ne' hd.ne']
  congr 1
  unfold right len
  field_simp
  ring

private theorem far_read :
    step L.v L.x L.p = Real.log ((L.right L.x - L.right L.p)/L.right L.x) := by
  have hx := sub_pos.mpr L.vx
  have hp := sub_pos.mpr L.vp
  have hv := sub_ne_zero.mpr L.vp.ne
  have hd := sub_pos.mpr L.uv
  rw [step,changeLog,← Real.log_div (sub_neg.mpr (L.xy.trans (L.ym.trans L.mp))).ne hv]
  congr 1
  unfold right len
  field_simp
  ring

theorem charge :
    (1+L.right L.d)*(1+L.right L.z)*(L.right L.x)^4 <
      (1+L.right L.x)^3*(1+L.right L.p)*(L.right L.x - L.right L.p)^2 := by
  have h := L.budget L.next_bound
  rw [L.rstep L.vd,L.rstep L.vz,L.rstep L.vx,L.rstep L.vp,L.near_read,L.far_read] at h
  have hd := L.rplus L.vd
  have hz := L.rplus L.vz
  have hx := L.rplus L.vx
  have hp := L.rplus L.vp
  have hm := sub_pos.mpr (L.rmono L.vx (L.xy.trans (L.ym.trans L.mp)))
  rw [Real.log_div (by positivity) hx.ne',Real.log_div hm.ne' hx.ne'] at h
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  norm_num
  linarith only [h]

end Layout

end
end SPR.N9.Opposed

