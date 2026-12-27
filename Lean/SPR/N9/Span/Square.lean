import SPR.N9.Span.Cross
import SPR.N9.Quintic.Terms

/-!
# The exact square and its two highest coefficients
-/

namespace SPR.N9.Span.Layout

open Polynomial Bands Ratio Shift

noncomputable section

variable (L : Layout)

open Quintic SPR.General.RadiusBound

def quart := (X - C L.a)*(X - C L.b)*(X - C L.x)*(X - C L.y)
def intercept := L.R.coeff 8

theorem square : L.R = C L.intercept * L.quart ^ 2 := by
  have hr := quartet L.ab (L.bc.trans (L.cd.trans (L.dh.trans L.hx))) (L.xγ.trans L.γy)
  have hp (i : Fin 4) : 0 < ![L.a,L.b,L.x,L.y] i :=
    L.low.pos.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : L.R.eval (![L.a,L.b,L.x,L.y] i) = 0 := by
    fin_cases i
    · exact L.low.zero true true (by decide) (by decide)
    · exact L.high.zero true true (by decide) (by decide)
    · exact L.late.zero true true (by decide) (by decide)
    exact L.last.zero true true (by decide) (by decide)
  obtain ⟨p,hp',hs⟩ := Sheet.divide (m := 0) (L.valid.sheet true true) hr.injective hp hz
  have he : L.R = L.quart^2 * p := by
    simpa only [nodeProduct,Fin.prod_univ_four,quart] using! hp'
  have hm : L.quart.Monic := by
    unfold quart
    exact (((monic_X_sub_C _).mul (monic_X_sub_C _)).mul
      (monic_X_sub_C _)).mul (monic_X_sub_C _)
  have hq : (L.quart ^ 2).natDegree = 8 := by
    unfold quart
    simp [natDegree_pow,natDegree_mul,X_sub_C_ne_zero]
  have h₁ : L.intercept = p.coeff 0 := by
    have h := (hm.pow 2).coeff_natDegree
    rw [hq] at h
    rw [intercept,he,show 8 = 8+0 by rfl,
      coeff_mul_add_eq_of_natDegree_le hq.le hs.degree,h,one_mul]
  rw [he,h₁,← eq_C_of_natDegree_le_zero hs.degree,mul_comm]

theorem lower_eval (t : ℝ) :
    L.R.eval t = L.intercept * ((t-L.a)*(t-L.b)*(t-L.x)*(t-L.y))^2 := by
  rw [L.square]
  simp only [quart,eval_mul,eval_C,eval_pow,eval_sub,eval_X]

theorem intercept_eq : L.intercept = L.A := L.valid.lead_eq true true

theorem intercept_pos : 0 < L.intercept := L.intercept_eq.trans_gt L.A_pos

theorem whole : 0 < L.Q.eval 0 := by
  have ha : 0 < L.a := L.low.pos
  have hb : 0 < L.b := L.high.pos
  have hx : 0 < L.x := L.late.pos
  have hy : 0 < L.y := L.last.pos
  have he : 0 < L.R.eval 0 := by
    rw [L.lower_eval]
    simp only [zero_sub]
    rw [mul_assoc _ (-L.x) (-L.y),neg_mul_neg,neg_mul_neg]
    exact mul_pos L.intercept_pos (sq_pos_of_pos (by positivity))
  rw [← L.R_eq,eval_sub,eval_mul,eval_mul,eval_C] at he
  have hn : (L.D.P false).eval 0 < 0 := by
    rw [L.valid.lo_factor]
    simp only [eval_mul,eval_C,eval_sub,eval_X,zero_sub,neg_mul_neg]
    exact mul_neg_of_pos_of_neg L.cubic_pos (mul_neg_of_pos_of_neg
      (mul_pos L.cp (L.cp.trans L.cd)) (neg_neg_of_pos (L.cp.trans L.cj)))
  have hw : 0 ≤ L.W.eval 0 := by
    rw [← coeff_zero_eq_eval_zero]
    exact L.valid.widths false 0
  linarith only [he,mul_nonpos_of_nonpos_of_nonneg hn.le hw]

theorem square_terms :
    Terms L.R 7 L.intercept (-2 * (L.a + L.b + L.x + L.y) * L.intercept) := by
  have h := (((((Terms.four L.a L.b L.x L.y).times L.a).times L.b).times L.x).times
    L.y).scale L.intercept
  rw [L.square,quart]
  convert h using 1 <;> ring


end
end SPR.N9.Span.Layout

