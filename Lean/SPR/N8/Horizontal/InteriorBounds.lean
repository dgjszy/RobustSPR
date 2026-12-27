import SPR.N8.Horizontal.Mix
import SPR.N8.Horizontal.Bounds

/-!
# Upper bounds for the normalized interior reading
-/

namespace SPR.N8.Horizontal

open Polynomial

noncomputable section

open Certificate.Grid

namespace Test

namespace Inside

variable {F : Scale} {b : Cell} (h : Inside F b)

include h

theorem near_lo : Lo (near b) F.v₀ := by
  rw [F.vzero]
  exact l1.div (h1.add (h.kh.div h.slo F.sp)) (by have := F.kp; have := F.sp; positivity)

theorem far_hi : Hi (far b) F.v₀ := by
  rw [F.vzero]
  exact h1.div (l1.add (h.kl.div h.shi F.sp)) (by have := F.kp; have := F.sp; positivity)

theorem first_hi : Hi (1 - 1 / (1 + (b 2).hi / (b 3).lo)) F.P₀ := by
  have hp := div_pos F.kp F.wp
  rw [F.pzero]
  exact h1.sub (l1.div (h1.add (h.kh.div h.wl F.wp)) (by positivity))
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right hp.le))

theorem next_hi : Hi (1 - 1 / (1 + ((b 2).hi / (b 3).lo + zh b))) F.P₁ := by
  have hp := add_pos (div_pos F.kp F.wp) F.zp
  rw [F.pone]
  exact h1.sub (l1.div (h1.add ((h.kh.div h.wl F.wp).add h.zhi)) (by positivity))
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right hp.le))

theorem mid_ok (hc : F.square (F.k + F.s) 1 ≤
    F.ceiling (F.k + F.s) 1 + F.bill (F.k + F.s) 1) : mid b = false := by
  have hp := div_pos F.kp F.sp
  have hr : Hi (1/(2+(b 2).lo/sh b)) F.P₂ := by
    rw [F.ptwo]
    exact h1.div (l2.add (h.kl.div h.shi F.sp)) (by positivity)
  have hu : Lo (1/(2+(b 2).hi/sl b)) F.P₂ := by
    rw [F.ptwo]
    exact l1.div (h2.add (h.kh.div h.slo F.sp)) (by positivity)
  have hv : Lo (1-far b) F.P₃ := by rw [F.pthree]; exact l1.sub h.far_hi F.v_le
  have ha := h1.sub (h.al.mul hv) ((mul_le_of_le_one_right F.ap.le F.pthree_le).trans F.at'.le)
  have he := h1.sub (h.el.mul hv) ((mul_le_of_le_one_right F.ep.le F.pthree_le).trans F.et.le)
  have hn := (((h.next_hi.mul (h1.sub hu F.ptwo_le)).mul ha).mul he).pow 2
  have hq := l1.sub h.next_hi F.pone_le
  have hj := l1.sub h.zhi F.zt.le
  have hm := h1.sub (hq.mul hj) (mul_le_one₀ (sub_le_self _ h.next_hi.nn)
    hj.nn (sub_le_self _ F.zp.le))
  have hd := ((h2.mul h.next_hi).mul hm).mul (h2.add (h.first_hi.mul (h1.add h.top)))
  have hs := l1.sub (h.discount_hi.mul hr)
    (mul_le_one₀ F.loss_one hr.nn F.ptwo_le)
  have hl := ((l1.sub hr F.ptwo_le).mul hs).pow 2
  apply Bool.eq_false_iff.mpr
  intro hw
  simp only [mid,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨h₁,h₂⟩ := hw
  have hg := hi_lt (hn.add hd) hl h₁ h₂
  rw [show 1-(1-F.P₁)*(1-F.z) = F.P₁+(1-F.P₁)*F.z by ring] at hg
  exact hg.not_ge (F.inside hc)

end Inside

end Test

end
end SPR.N8.Horizontal
