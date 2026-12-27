import SPR.N9.Roof.Gate
import SPR.N8.Horizontal.LeftTest
import SPR.N8.Horizontal.RightTest
import SPR.N8.Horizontal.Half

/-!
# The test for the paid interior reading
-/

namespace SPR.N9.Roof

noncomputable section

open SPR.N8 SPR.N8.Horizontal SPR.N8.Horizontal.Test Certificate.Grid

def Interior (F : Scale) : Prop :=
    ((1 - F.P₂) * (1 - F.loss * F.P₂)) ^ 2 ≤
      (F.P₁ * (1 - F.a * F.P₃) * (1 - F.η * F.P₃)) ^ 2 * (1 - F.P₂) +
        2 * F.P₁ * (F.P₁ + (1 - F.P₁) * ((F.η * F.w + F.z) / 2)) *
          (2 + F.P₀ * (1 + F.a * F.η))

theorem mid_reject {F : Scale} {b : Cell} (h : Inside F b) (hc : Interior F) :
    midpoint b = false := by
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
  have hn := (((h.next_hi.mul ha).mul he).pow 2).mul (h1.sub hu F.ptwo_le)
  have hq := l1.sub h.next_hi F.pone_le
  have hi := ((h.eh.mul h.wh).add h.zhi).div l2 (by norm_num)
  have hw := (mul_lt_of_lt_one_right F.ep F.wt).trans F.et
  have hdv : (F.η*F.w+F.z)/2 ≤ 1 := by linarith only [hw,F.zt]
  have hj := l1.sub hi hdv
  have hm := h1.sub (hq.mul hj) (mul_le_one₀ (sub_le_self _ h.next_hi.nn)
    hj.nn (sub_le_self _ hi.nn))
  have hd := ((h2.mul h.next_hi).mul hm).mul (h2.add (h.first_hi.mul (h1.add h.top)))
  have hs := l1.sub (h.discount_hi.mul hr)
    (mul_le_one₀ F.loss_one hr.nn F.ptwo_le)
  have hl := ((l1.sub hr F.ptwo_le).mul hs).pow 2
  apply Bool.eq_false_iff.mpr
  intro hw
  simp only [midpoint,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨h₁,h₂⟩ := hw
  have hg := hi_lt (hn.add hd) hl h₁ h₂
  rw [show 1-(1-F.P₁)*(1-(F.η*F.w+F.z)/2) =
    F.P₁+(1-F.P₁)*((F.η*F.w+F.z)/2) by ring] at hg
  exact hg.not_ge hc


end
end SPR.N9.Roof

