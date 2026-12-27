import SPR.N9.Hub.Early
import SPR.N9.Hub.Late
import SPR.N9.Hub.Axes
import SPR.N9.Pivot.Actual

/-!
# The direct single-end reading as an octic source
-/

namespace SPR.N9.Hub

noncomputable section


open Polynomial Bands Ratio Short

namespace Block

variable (B : Block)

variable (h : B.D.Valid)
include h

theorem coeff_neg : (B.D.P true).coeff 3 < 0 := by
  have hp : (B.D.P true).eval B.a < 0 := B.low.sign true
  rw [h.cubic,eval_mul,eval_C,eval_mul,eval_mul,eval_sub,eval_sub,eval_sub,eval_X,
    eval_C,eval_C,eval_C] at hp
  have hd := B.shape.ab.trans B.shape.bd
  have hj := hd.trans (B.shape.dx.trans (B.shape.xy.trans
    (B.shape.yh.trans B.shape.hj)))
  exact neg_of_mul_neg_left hp (mul_pos_of_neg_of_neg
    (mul_neg_of_pos_of_neg (sub_pos.mpr B.shape.ca) (sub_neg.mpr hd)) (sub_neg.mpr hj)).le

theorem top_le : B.S.coeff 8 ≤ B.amp := by
  have h₁ : (X * B.D.P true).natDegree ≤ 4 :=
    natDegree_mul_le.trans (Nat.add_le_add natDegree_X.le h.lo)
  rw [S,Data.Q,coeff_add,show 8 = 4+4 by rfl,
    coeff_mul_add_eq_of_natDegree_le h.hi (h.edge false false),
    coeff_mul_add_eq_of_natDegree_le h₁ (h.edge true true),show 4 = 3+1 by rfl,coeff_X_mul]
  exact add_le_of_nonpos_right (mul_neg_of_neg_of_pos (B.coeff_neg h) (h.top _ _)).le

theorem short_rise :
    step B.a B.b 0 + step B.a B.b B.u + step B.a B.b B.v + step B.a B.b B.N <
      growth B.a B.b B.S := by
  have hh := B.first
  rw [B.low.odd_growth B.high h,show step B.a B.b B.c + step B.a B.b B.d +
    step B.a B.b B.j = step B.a B.b (B.D.w 2) + step B.a B.b (B.D.w 4) +
      step B.a B.b (B.D.w 6) by rfl,sub_self,add_zero] at hh
  exact hh

theorem actual : ∃ A : SPR.N8.Central.Data, A.toLayout = B.shape ∧ A.S = B.S := by
  have hv := B.join (-((B.D.P true).coeff 3)) (fun _ ↦ 1) (by
    intro t
    conv_lhs => rw [h.cubic]
    rw [eval_mul,eval_C,eval_mul,eval_mul,eval_sub,eval_sub,eval_sub,eval_X,
      eval_C,eval_C,eval_C]
    unfold c d j
    ring)
  have hd := h.sheet false true
  apply Pivot.Sample.actual (P := B.P) (W := B.E) (K := B.amp)
    (f := fun t ↦ -((B.D.P true).coeff 3) * B.H.coeff 4 * 1 * (B.o - t))
  refine ⟨hv,mul_pos h.lead (h.top _ _),B.top_le h,hd.degree,hd.nonneg,B.zu,B.zv,
    B.late_pos B.last,B.four,?_,?_,B.low.sign false,B.high.sign false,B.early_zero B.low,
    B.early_zero B.high,B.late_pos B.late,Or.inr ?_,B.short_rise h,B.final_bound⟩
  · exact ⟨(natDegree_sub_le _ _).trans (max_le (h.edge false true) (h.edge false false)),
      h.widths false,h.pos false⟩
  · intro t ht
    have eq : B.S.eval t + B.P.eval t * B.E.eval t = (B.D.Q true true).eval t := by
      simp only [S,P,E,Data.Q,Data.W,eval_add,eval_mul,eval_sub]
      ring
    rw [eq]
    exact (h.sheet true true).nonneg t ht.le
  have hp := mul_pos (neg_pos.mpr (B.coeff_neg h)) (h.top true true)
  have hs := B.shape.ea.trans (B.shape.ab.trans B.shape.bs)
  linarith! only [mul_pos hp (mul_pos (sub_pos.mpr hs) (sub_pos.mpr B.no))]

end Block

end
end SPR.N9.Hub

