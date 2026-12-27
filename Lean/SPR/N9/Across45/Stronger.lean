import SPR.N9.Across45.Distance

/-!
# Reading the third true lower root in place of a fourth-band contact
-/

namespace SPR.N9.Across45

noncomputable section

open Polynomial Normal Bands Ratio

namespace Layout

variable (L : Layout)

private theorem near_read :
    step L.v L.k L.u = Real.log ((1+L.right L.k)/L.right L.k) := by
  have hd := sub_pos.mpr L.uv
  have hx := sub_pos.mpr L.vk
  rw [step,changeLog,← Real.log_div (sub_pos.mpr (L.uv.trans L.vk)).ne' hd.ne']
  congr 1
  unfold right len
  field_simp
  ring

private theorem far_read :
    step L.v L.k L.p = Real.log ((L.right L.k - L.right L.p)/L.right L.k) := by
  have hx := sub_pos.mpr L.vk
  have hp := sub_pos.mpr L.vp
  have hv := sub_ne_zero.mpr L.vp.ne
  have hd := sub_pos.mpr L.uv
  rw [step,changeLog,← Real.log_div (sub_neg.mpr (L.kγ.trans (L.γj.trans (L.jm.trans L.mp)))).ne hv]
  congr 1
  unfold right len
  field_simp
  ring

theorem charge :
    (1+L.right L.d)*(1+L.right L.z)*(L.right L.k)^4 <
      (1+L.right L.k)^3*(1+L.right L.p)*(L.right L.k - L.right L.p)^2 := by
  have h := L.budget L.next_bound
  rw [L.rstep L.vd,L.rstep L.vz,L.rstep L.vk,L.rstep L.vp,L.near_read,L.far_read] at h
  have hd := L.rplus L.vd
  have hz := L.rplus L.vz
  have hx := L.rplus L.vk
  have hp := L.rplus L.vp
  have hm := sub_pos.mpr (L.rmono L.vk (L.kγ.trans (L.γj.trans (L.jm.trans L.mp))))
  rw [Real.log_div (by positivity) hx.ne',Real.log_div hm.ne' hx.ne'] at h
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow]
  norm_num
  linarith only [h]

end Layout

end
end SPR.N9.Across45
