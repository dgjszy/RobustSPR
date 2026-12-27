import SPR.N9.Minor.Early
import SPR.N9.Minor.Shift
import SPR.N9.Quartet.Rate

/-!
# The derivative of the physical lower-even spectrum at the first two
-/

namespace SPR.N9.Minor

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Five (Form)

namespace Frame

variable (L : Frame)

open SPR.N8.Fourth (Rate)
open Filter Topology

def minusX (t : ℝ) := (t - L.r) * (L.s - t) * (L.h - t) * (L.l - t)

theorem minusX_ok : 0 < L.minusX L.b :=
  mul_pos (mul_pos (mul_pos (sub_pos.mpr L.rb) (sub_pos.mpr (L.bu.trans L.us)))
    (sub_pos.mpr (L.bu.trans (L.uw.trans L.wh))))
      (sub_pos.mpr (L.bu.trans (L.uw.trans (L.wh.trans L.hl))))

theorem minusX_eq (t : ℝ) : L.minusX t = -(L.D.P false).eval t := by
  rw [L.ok.weak_eval,L.weak,one_mul]
  change L.minusX t = -((t - L.r) * (t - L.s) * (t - L.h) * (t - L.l))
  rw [minusX,← neg_sub t L.s,← neg_sub t L.h,← neg_sub t L.l]
  simp only [mul_neg,neg_mul,neg_neg]

theorem minusX_D : Rate L.b L.minusX L.slope := by
  rw [slope,sub_eq_add_neg,sub_eq_add_neg,sub_eq_add_neg]
  exact (((Quartet.rise L.rb).mul (Quartet.down (L.bu.trans L.us))).mul
    (Quartet.down (L.bu.trans (L.uw.trans L.wh)))).mul
    (Quartet.down (L.bu.trans (L.uw.trans (L.wh.trans L.hl))))

theorem even_gap (t : ℝ) : L.Q.eval t + (-L.minusX t) * L.E.eval t = L.K.eval t := by
  simp only [L.minusX_eq,Q,K,E,Data.W,Data.Q,eval_add,eval_mul,eval_sub]
  ring

theorem Qb : 0 < L.Q.eval L.b := by
  have he := (L.even_gap L.b).trans (L.a₁.zero true true (by decide) (by decide))
  linarith only [he,mul_pos L.minusX_ok (L.even.pos _ L.bp)]

theorem Qrate : Rate L.b (fun t ↦ L.Q.eval t) (L.slope + SPR.N8.Middle.slope L.E L.b) := by
  have h₁ := Quartet.polynomial _ L.Qb
  have h₂ := (Rate.constant (-1)).mul L.minusX_D
  simp only [zero_add,neg_one_mul] at h₂
  have hz : L.K.eval L.b = 0 := L.a₁.zero true true (by decide) (by decide)
  have hm : IsLocalMin (fun t ↦ L.Q.eval t + (-L.minusX t) * L.E.eval t) L.b := by
    simp_rw [L.even_gap]
    filter_upwards [lt_mem_nhds L.bp] with t ht
    rw [hz]
    exact (L.ok.sheet true true).nonneg _ (le_of_lt ht)
  have he := h₁.equal (h₂.mul (Quartet.polynomial _ (L.even.pos _ L.bp)))
    hm ((L.even_gap L.b).trans hz) L.Qb
  rw [he] at h₁
  exact h₁
end Frame

end
end SPR.N9.Minor

