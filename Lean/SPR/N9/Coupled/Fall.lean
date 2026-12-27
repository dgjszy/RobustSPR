import SPR.N9.Coupled.Neighbors

/-!
# The new factor descends through the marked root
-/
namespace SPR.N9.Coupled
noncomputable section

open Polynomial Bands Ratio Shift

variable {a π γ δ ξ β n w k : ℝ}

theorem fall (hp : 0 < k) (ha : a < ξ) (hξ : ξ < π) (hπ : π < β)
    (hβ : β < γ) (hγ : γ < n) (hn : n < δ) (hδ : δ < w) :
    (derivative (jointFactor k a π γ δ ξ β n w)).eval a < 0 := by
  simp only [jointFactor,part,derivative_mul,derivative_sub,derivative_C,derivative_X,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_one,sub_self,sub_zero,
    zero_mul,add_zero,zero_add,one_mul]
  have h₁ := ha.trans hξ
  have h₂ := h₁.trans hπ
  have h₃ := h₂.trans hβ
  have h₄ := h₃.trans hγ
  have h₅ := h₄.trans hn
  exact mul_neg_of_pos_of_neg hp (mul_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (sub_neg.mpr h₁) (sub_neg.mpr h₃))
      (sub_neg.mpr h₅))
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr h₂)) (sub_neg.mpr h₄))
      (sub_neg.mpr (h₅.trans hδ))))

theorem fall_at {M K J S : ℝ[X]} (hz : K.eval a = 0) (hd : (derivative K).eval a = 0)
    (hj : J.eval a = 0) (hs : 0 < S.eval a) (ht : (derivative J).eval a < 0) :
    (derivative (M*K+J*S)).eval a < 0 := by
  simp only [derivative_add,derivative_mul,eval_add,eval_mul,hz,hd,hj,mul_zero,zero_mul,
    zero_add,add_zero]
  exact mul_neg_of_neg_of_pos ht hs

end
end SPR.N9.Coupled
