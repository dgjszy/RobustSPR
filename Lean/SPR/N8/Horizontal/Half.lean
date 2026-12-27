import SPR.N8.Horizontal.Bounds

/-!
# The small-width test, with the lower bound clipped at zero
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem charge_hi : Hi (small b) F.smallPrice := by
  have hg := h.Jhi.div h.kl F.kp
  have hv := (((h.wh.pow 2).mul h.th).mul h.high).div (h.kl.pow 2) (sq_pos_of_pos F.kp)
  exact (h.eh.mul (((h3.add (h3.mul hg)).add (hg.pow 2)).add hv)).div
    (l1.sub h.ah F.at'.le) (sub_pos.mpr F.at')

theorem half_ok : half b = false := by
  have h₁ := l1.div h2 (by norm_num)
  have h₂ := h1.div l2 (by norm_num)
  have h₃ := l1.sub h.Jhi F.jt.le
  have h₄ := l1.sub (h.Jhi.mul h₂) ((mul_le_of_le_one_right F.jp.le
    (by norm_num : (1:ℝ)/2 ≤ 1)).trans F.jt.le)
  have hv : Lo ((1-jh b)*(1-jh b*(1/2))*(1+(b 2).lo*(1/2))*(1+(b 0).lo*(b 2).lo))
      (F.minimum (1/2)) :=
    (((h₃.mul h₄).mul (l1.add (h.kl.mul h₁))).mul (l1.add (h.al.mul h.kl)))
  have he := h₁.mul (l1.clip ((h.wh.pow 2).mul h.charge_hi))
  have hr := l1.div h.charge_hi (zero_lt_one.trans F.paid)
  have hp := mul_le_of_le_one_right hr.nn (by norm_num : (1:ℝ)/2 ≤ 1)
  have hu := h1.sub (hr.mul h₁) (hp.trans (F.reciprocal.trans F.ft).le)
  exact (hu.pow 2).reject (he.mul hv) F.half

end Inside

end Test

end
end SPR.N8.Horizontal
