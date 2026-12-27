import SPR.N9.Seven.Separation

/-!
# The normalized layout obtained from the actual seven pins
-/

namespace SPR.N9.Seven

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame

variable (L : Frame)

private theorem short {r s a b : ℝ} (hr : r < a) (ha : a < b) (hs : b < s)
    (h : 0 < step a b r + step a b s) : a + b < r + s := by
  have hp := sub_pos.mpr hr
  have hq := sub_pos.mpr (hr.trans ha)
  have hu := sub_pos.mpr (ha.trans hs)
  have hv := sub_pos.mpr hs
  rw [step,step,← neg_sub s a,← neg_sub s b,change_neg,changeLog,changeLog] at h
  have hh : Real.log ((a - r) * (s - a)) < Real.log ((b - r) * (s - b)) := by
    rw [Real.log_mul hp.ne' hu.ne',Real.log_mul hq.ne' hv.ne']
    linarith only [h]
  have he := (Real.log_lt_log_iff (mul_pos hp hu) (mul_pos hq hv)).mp hh
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr ha).le
  linarith only [he]

theorem short_chord : L.a + L.b < L.r + L.s :=
  short L.layout.ra L.ab L.layout.bs L.prefix_growth

variable {g : ℝ} (H : L.Pole g)

/-- No dilation or change of widths is made. -/
def stage : Stage :=
  ⟨⟨L.layout,L.short_chord,L.price,L.yh⟩,L.z,L.p,L.o,g,L.lz,L.nz,L.zp,L.po,H.pos⟩

theorem factor (t : ℝ) : L.Q.eval t = L.scale * (L.stage H).S t := by
  rw [H.identity,L.leading]
  simp only [Relay.quad,eval_mul,eval_pow,eval_add,eval_C,eval_X,eval_sub]
  change _ = L.scale * (((t - L.x) * (t - L.y)) ^ 2 * ((t - L.τ) ^ 2*
    ((L.p - t) ^ 2 * (L.gain * L.H.coeff 4 * (t + g)))))
  have hh : L.scale * L.gain = L.Y.coeff 4 := mul_div_cancel₀ _ L.sp.ne'
  linear_combination -((t - L.x) * (t - L.y) * (t - L.τ) * (L.p - t)) ^ 2*
    L.H.coeff 4 * (t + g) * hh

end Frame

end
end SPR.N9.Seven

