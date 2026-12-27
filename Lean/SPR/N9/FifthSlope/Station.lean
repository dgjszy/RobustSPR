import SPR.N9.FifthSlope.Divide
import SPR.N8.Fourth.Contact

/-!
# The true first derivative at the fifth mark in either physical orientation
-/
namespace SPR.N9.Twelve.Frame.Fifth
noncomputable section
open SPR.N8 Fourth Filter Topology
variable {D : Frame} (F : D.Fifth)

def cornerAt (t : ℝ) := D.weak t * D.low t + D.g * F.θ *
  ((t - D.c) * (t - D.d) * (t - D.j) * ((t - F.ε) * (t - F.ξ) * (t - F.u) * (t - F.N)))

def Minimum : Prop := IsLocalMin F.cornerAt F.v

/-- A rate in which none of the early roots of the opposite odd block occurs. -/
def debit := 1 / (F.v - D.r) + 1 / (F.v - D.s) - 1 / (F.v - D.c) - 1 / (F.v - D.η) +
  1 / (D.d - F.v) - 1 / (D.h - F.v) - 1 / (D.k - F.v)

def rateExtra := (1 / (F.v - D.α) - 1 / F.v) +
  (1 / (D.j - F.v) - 1 / (D.l - F.v)) + (1 / (F.N - F.v) - 1 / (D.n - F.v))

theorem rateExtra_pos : 0 < F.rateExtra := by
  refine add_pos (add_pos (sub_pos.mpr ?_) (sub_pos.mpr ?_)) (sub_pos.mpr ?_)
  · exact one_div_lt_one_div_of_lt (sub_pos.mpr F.av) (sub_lt_self _ D.αp)
  · exact one_div_lt_one_div_of_lt (sub_pos.mpr F.vj) (sub_lt_sub_right (D.jδ.trans D.δl) _)
  · exact one_div_lt_one_div_of_lt (sub_pos.mpr F.vN) (sub_lt_sub_right F.nN _)

private theorem factor {t a : ℝ} (h : t ≠ a) :
    Rate t (fun z => z - a) (1 / (t - a)) := by
  unfold Rate
  rw [mul_one_div, div_self (sub_ne_zero.mpr h)]
  exact (hasDerivAt_id' t).sub_const a

theorem station (m : F.Minimum) :
    1 / (F.v - D.i) + F.debit + F.rateExtra = F.logSlope := by
  have hr := D.rs'.trans F.sv
  have hl := F.vj.trans (D.jδ.trans D.δl)
  have hi := F.iu.trans F.uv
  have hk := F.vb.trans D.βk
  have hn := F.vN.trans F.nN
  have h₁ := (((factor hr.ne').mul (factor F.sv.ne')).mul (factor F.vh.ne)).mul (factor hl.ne)
  have h₂ := (((factor F.av.ne').mul (factor hi.ne')).mul (factor hk.ne)).mul (factor hn.ne)
  have h₃ := ((factor F.cv.ne').mul (factor F.vd.ne)).mul (factor F.vj.ne)
  have he := F.e0.trans F.vp
  have h₄ := (((factor he.ne').mul (factor F.ξv.ne')).mul (factor F.uv.ne')).mul (factor F.vN.ne)
  have hp : 0 < D.weak F.v * D.low F.v :=
    mul_pos (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hr) (sub_pos.mpr F.sv)) (sub_neg.mpr F.vh))
      (sub_neg.mpr hl))
      (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr F.av) (sub_pos.mpr hi)) (sub_neg.mpr hk))
        (sub_neg.mpr hn))
  have h := (h₁.mul h₂).equal ((Rate.constant (D.g * F.θ)).mul (h₃.mul h₄)) m F.actual hp
  unfold debit rateExtra logSlope
  rw [← neg_sub F.v D.d, ← neg_sub F.v D.h, ← neg_sub F.v D.k,
    ← neg_sub F.v D.j, ← neg_sub F.v D.l, ← neg_sub F.v F.N, ← neg_sub F.v D.n]
  simp only [div_neg]
  linarith only [h]

end
end SPR.N9.Twelve.Frame.Fifth
