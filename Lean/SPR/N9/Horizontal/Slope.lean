import SPR.N9.Horizontal.Initial

/-!
# Strict initial rate and rising chord on the repeated-pole quotient
-/

namespace SPR.N9.Crown.Layout

open Polynomial Bands Ratio Normal Tangent

noncomputable section

variable (L : Layout 5)


namespace Residual

variable {L} {p : ℝ[X]} (h : L.Residual p)
include h

theorem tangent : ∃ s : ℝ, 0 < s ∧
    (L.b-L.a)*p.derivative.eval L.a = (-L.deficit 0 + s)*p.eval L.a := by
  have hp := h.pos (L.one_pos L.low)
  have h₁ := Reading.linear (y := L.b) (L.ab.trans L.bu).ne
  have h₂ := Reading.linear (y := L.b) (L.ab.trans L.bv).ne
  let σ := (L.b-L.a)*p.derivative.eval L.a / p.eval L.a
  have h₃ : Reading L.a L.b p (p.eval L.b/p.eval L.a) σ :=
    ⟨hp.ne',(div_mul_cancel₀ _ hp.ne').symm,(div_mul_cancel₀ _ hp.ne').symm⟩
  have hq := (h₁.mul h₂).sq.mul h₃
  rw [← h.factor] at hq
  obtain ⟨m,hm⟩ := L.reference_read
  obtain ⟨v,s,hs,hg⟩ := Tangent.width (L.valid.widths true) L.low.pos L.ab
    (L.valid.pos true _ L.low.pos)
  have he := (hq.agree ((L.X_read.mul hm).mul hs) L.marks.1 L.low.pos
    L.marks.2.1 L.marks.2.2).2
  refine ⟨σ+L.deficit 0,?_,by rw [add_comm σ,neg_add_cancel_left]; exact h₃.tan⟩
  have hd := L.deficit_bound
  unfold deficit Tangent.gap at he hd ⊢
  linarith only [he,hg.nonneg,hd]

theorem rising_rate : 0 < Pole.slope p L.y L.a := by
  have ha : 0 < L.a := L.low.pos
  have hy := L.ac.trans (L.cγ.trans L.γy)
  have h₁ := sub_pos.mpr hy
  have h₂ := sub_pos.mpr L.ab
  have hh := Pole.poles_pos ha hy
  have hp := h.pos (L.one_pos L.low)
  obtain ⟨s,hs,he⟩ := h.tangent
  have hv : (L.b-L.a)*p.eval L.a < (L.b-L.a)*p.derivative.eval L.a*L.a := by
    rw [he,deficit,Tangent.gap,zero_sub,div_neg,neg_neg,add_mul,add_mul,
      mul_right_comm (_ / _),div_mul_cancel₀ _ ha.ne']
    exact lt_add_of_pos_right _ (mul_pos (mul_pos hs hp) ha)
  have hd := (mul_lt_mul_iff_right₀ h₂).mp
    (show (L.b-L.a)*p.eval L.a < (L.b-L.a)*(p.derivative.eval L.a*L.a) by
      rw [← mul_assoc]; exact hv)
  apply div_pos _ hh
  rw [sub_pos,Pole.value,div_mul_eq_mul_div,div_lt_iff₀ hh,Pole.eval_poles,Pole.poles]
  simp only [derivative_mul,eval_add,eval_mul,derivative_X,one_mul,
    derivative_X_sub_C_sq,eval_pow,eval_sub,eval_X,eval_C]
  linarith only [mul_lt_mul_of_pos_right hd (sq_pos_of_pos h₁),
    mul_pos (mul_pos hp ha) h₁]

end Residual


end
end SPR.N9.Crown.Layout


