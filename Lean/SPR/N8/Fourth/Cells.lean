import SPR.N8.Fourth.Bounds

/-!
# Enclosing all measured distances by directed rational bounds
-/

namespace SPR.N8.Fourth

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

namespace Inside

variable {F : Window} {b : Cell} (h : Inside F b)

include h

theorem xlo : Lo (xl b) F.x := h.tl.mul h.rl
theorem xhi : Hi (xh b) F.x := h.th.mul h.rh
theorem zlo : Lo (zl b) F.z := h.xlo.mul h.yl
theorem zhi : Hi (zh b) F.z := h.xhi.mul h.yh
theorem klo : Lo (kl b) F.k := (l1.add h.sl).pow 2
theorem alo : Lo (al b) F.a := h.klo.mul h.rl

theorem dlo : Lo (dl b) F.D := by
  have hh : F.s^2 ≤ 1 := by linarith only [F.ss,F.dp]
  rw [← F.de]
  exact l1.sub (h.sh.pow 2) hh

theorem vlo : Lo (vl b) F.V := by
  rw [← F.yd,mul_comm]
  exact h.dlo.mul h.yl

theorem vhi : Hi (vh b) F.V := by
  have hh : F.s^2 ≤ 1 := by linarith only [F.ss,F.dp]
  have hd : Hi (1-(b 3).lo^2) F.D := by rw [← F.de]; exact h1.sub (h.sl.pow 2) hh
  rw [← F.yd,mul_comm]
  exact hd.mul h.yh

theorem ulo : Lo (ul b) F.U := by rw [← F.xv]; exact h.xlo.mul h.vlo
theorem uhi : Hi (uh b) F.U := by rw [← F.xv]; exact h.xhi.mul h.vhi
theorem blo : Lo (bl b) F.B := by rw [← F.tv]; exact h.tl.mul h.vlo

theorem fee_lo : Lo (fee b) F.cost :=
  ((l2.mul (inc_lo (h.alo.mul h.vlo) (mul_pos F.a_pos F.vp))).add (inc_lo h.blo F.bp)).add
    (gap_lo h.ulo F.ut)

theorem mlo : Lo (ml b) F.m :=
  ((l2.mul (unit_lo h.alo h.vhi F.a_pos)).add (unit_lo h.tl h.vhi F.tp)).add
    (h.xlo.div (h1.sub h.ulo F.ut.le) (sub_pos.mpr F.ut))

theorem Rhi : Hi (Rh b) F.R := by
  rw [F.R_eq]
  exact ((h.sh.mul (h1.add (h.th.mul h.yh))).pow 2).div
    ((l1.sub h.zhi F.zt.le).mul (l1.sub h.yh F.yt.le))
    (mul_pos (sub_pos.mpr F.zt) (sub_pos.mpr F.yt))

theorem share_hi : Hi (share b) (2 * F.t / (F.k + F.t)) := by
  have := F.tp
  have := F.kp
  rw [show 2*F.t/(F.k+F.t) = 2*plus (F.t/F.k) by unfold plus; field_simp]
  exact h2.mul (inc_hi (h.th.div h.klo F.kp) (div_pos F.tp F.kp))

end Inside

end Test

end
end SPR.N8.Fourth
