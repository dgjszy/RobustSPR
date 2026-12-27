import SPR.N9.Short.Cross

/-!
# The exact constant times the fourth contact square
-/

namespace SPR.N9.Short.Layout

open Polynomial Bands Ratio

noncomputable section

variable (L : Layout 5)


open Quintic SPR.General.RadiusBound

def quart := (X - C L.a)*(X - C L.b)*(X - C L.x)*(X - C L.y)
def intercept := L.R.coeff 8

theorem square : L.R = C L.intercept * L.quart ^ 2 := by
  have hr := quartet L.ab (L.bc.trans (L.cd.trans (L.dh.trans L.hx))) (L.xγ.trans L.γy)
  have hp (i : Fin 4) : 0 < ![L.a,L.b,L.x,L.y] i :=
    L.low.pos.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : L.R.eval (![L.a,L.b,L.x,L.y] i) = 0 := by
    fin_cases i
    · exact L.low.zero true false (by decide) (by decide)
    · exact L.high.zero true false (by decide) (by decide)
    · exact L.late.zero true false (by decide) (by decide)
    exact L.last.zero true false (by decide) (by decide)
  obtain ⟨p,hp',hs⟩ := Sheet.divide (m := 0) (L.valid.sheet true false) hr.injective hp hz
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

theorem intercept_pos : 0 < L.intercept := by
  have he : 0 < L.R.eval 0 := by
    simpa only [R,Data.Q,eval_mul,eval_X,eval_add,zero_mul,add_zero] using
      mul_pos L.valid.start (L.valid.initial false true)
  rw [L.lower_eval] at he
  exact pos_of_mul_pos_left he (sq_nonneg _)

theorem intercept_lt : L.intercept < L.A := by
  rw [intercept,R,L.high_eq]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos L.neg (L.valid.top _ _))

theorem square_terms :
    Terms L.R 7 L.intercept (-2 * (L.a + L.b + L.x + L.y) * L.intercept) := by
  have h := (((((Terms.four L.a L.b L.x L.y).times L.a).times L.b).times L.x).times
    L.y).scale L.intercept
  rw [L.square,quart]
  convert h using 1 <;> ring

end
end SPR.N9.Short.Layout

