import SPR.N8.Horizontal.Points

/-!
# The common scalar bounds and the two early derivative tests
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem top : Hi (oh b) (F.a * F.η) := h.ah.mul h.eh
theorem high : Hi (height b) F.height :=
  (h1.add (h.wh.pow 2)).add (h.kh.mul (h1.add h.top))
theorem mass : Lo (ml b) F.m := h.al.mul ((h.kl.div h.wh F.wp).pow 2)
theorem k_ok : (1 : Fr).valid (ml b) = false := h1.reject h.mass F.mt
theorem zlo : Lo (zl b) F.z := (h.el.mul h.wl).mul h.tl
theorem zhi : Hi (zh b) F.z := (h.eh.mul h.wh).mul h.th
theorem slo : Lo (sl b) F.s := by rw [F.sw]; exact h.wl.mul h.zlo
theorem shi : Hi (sh b) F.s := by rw [F.sw]; exact h.wh.mul h.zhi
theorem Jhi : Hi (jh b) F.J := h.eh.mul (h.wh.pow 2)
theorem discount_hi : Hi (loss b) F.loss := by
  have he : Hi (charge b) F.feeCost :=
    h.zhi.add ((h1.add h.top).mul (h.kh.div h.wl F.wp))
  have hp := F.zp
  have hg := F.loss_nn
  refine (h1.weaken hg F.loss_one).best (.best ?_ ?_)
  · exact (he.div (l1.add (l3.mul h.zlo)) (by positivity)).weaken hg F.discount
  · exact (((h1.sub h.tl F.tt.le).mul he).div (l1.sub h.zhi F.zt.le)
      (sub_pos.mpr F.zt)).weaken hg F.discount'

theorem pay_ok : pay b = false := by
  have ha := (h.kl.mul h.tl).mul (h.al.add h.el)
  have he := (h.zhi.pow 2).mul h.high
  have ht := l1.sub h.eh F.et.le
  have hl := l1.sub h.discount_hi F.loss_one
  have hq : (1-F.loss)/2 ≤ F.A := by
    linarith only [F.ba, show 1-(F.A+F.B) ≤ F.loss from le_max_right _ _]
  have hh := (F.charged (div_nonneg hl.nn (by norm_num : (0:ℝ) ≤ 2)) hq).trans_le
    F.credit
  dsimp only [pay]
  rw [he.reject (h.mass.mul ((ht.mul h.mass).add ha)) F.payment,
    he.reject (h.mass.mul ((ht.mul (hl.div h2 (by norm_num))).add ha)) hh]
  rfl

end Inside

end Test

end
end SPR.N8.Horizontal
