import SPR.N8.Vertical.Points

/-!
# The common scalar bounds and the first derivative test
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open Certificate.Grid

open Horizontal.Test

namespace Test

namespace Inside

variable {F : Full} {b : Cell} (h : Inside F b)

include h

theorem top : Hi (oh b) (F.a * F.η) := h.ah.mul h.eh
theorem high : Hi (height b) F.bound :=
  (h2.add (h2.mul (h.wh.pow 2))).add (h.kh.mul (h1.add h.top))
theorem mass : Lo (ml b) F.m := h.al.mul ((h.kl.div h.wh F.wp).pow 2)
theorem k_ok : (1 : Fr).valid (ml b) = false := h1.reject h.mass F.mt
theorem zlo : Lo (zl b) F.z := (h.el.mul h.wl).mul h.tl
theorem zhi : Hi (zh b) F.z := (h.eh.mul h.wh).mul h.th
theorem slo : Lo (sl b) F.s := by rw [F.sw]; exact h.wl.mul h.zlo
theorem shi : Hi (sh b) F.s := by rw [F.sw]; exact h.wh.mul h.zhi
theorem pay_ok : pay b = false := by
  have ha := (h.kl.mul h.tl).mul (h.al.add h.el)
  have ht := l1.sub h.eh F.et.le
  exact ((h.zhi.pow 2).mul h.high).reject (h.mass.mul ((ht.mul h.mass).add ha)) F.payment

end Inside

end Test

end
end SPR.N8.Vertical

