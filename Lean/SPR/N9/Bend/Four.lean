import SPR.N9.Bend.Threshold

/-!
# The four actual roots of the opposite corner and its value at b
-/

namespace SPR.N9.Bend

noncomputable section


open SplitGain Normal

namespace Pair

variable (P : Pair)


open Polynomial Ratio SPR.General.RadiusBound

theorem k_read (t : ℝ) :
    P.L.K.eval t = P.L.Q.eval t + P.L.X.eval t * P.L.E.eval t := by
  simp only [Frame.K,Frame.Q,Frame.X,Frame.E,Data.W,Data.Q,
    eval_mul,eval_sub,eval_add,eval_X]
  ring

theorem p_read (t : ℝ) :
    P.L.P.eval t = P.L.K.eval t - t * P.L.C.eval t * P.L.W.eval t := by
  simp only [Frame.P,Frame.K,Frame.C,Frame.W,Data.W,Data.Q,
    eval_mul,eval_sub,eval_add,eval_X]
  ring

theorem q_pos : 0 < P.L.Q.eval P.b := by
  have he := P.second.zero true false (by decide) (by decide)
  change P.L.P.eval P.b = 0 at he
  rw [P.p_read,P.k_read] at he
  have hn := mul_neg_of_neg_of_pos (show P.L.X.eval P.b < 0 from P.second.sign false)
    (P.L.ok.pos false _ P.second.pos)
  have hp := mul_pos (mul_pos P.second.pos (show 0 < P.L.C.eval P.b from P.second.sign true))
    (P.L.ok.pos true _ P.second.pos)
  linarith only [he,hn,hp]

variable (m : Pin P.L.D 7 false) (q : Pin P.L.D 7 true)

theorem lm : P.L.l < m.t := m.left 7 (by decide) (by decide)
theorem mq : m.t < q.t := (m.before true true 3 (by decide) (by decide)).trans
  (q.after true true 3 (by decide) (by decide))
theorem qz : q.t < P.L.z := q.right 8 (by decide) (by decide)

theorem factor :
    ∃ k w : ℝ, 0 ≤ k ∧ 0 ≤ w ∧ 0 < k * P.b + w ∧
      ∀ t, P.L.Q.eval t = (k * t + w) *
        ((t - P.L.u) * (t - P.L.v) * (t - m.t) * (t - q.t)) ^ 2 := by
  have h := P.L.vh.trans (P.L.hj.trans (P.L.jl.trans (P.lm m)))
  have hr := quartet P.L.uv h (P.mq m q)
  have hp (i : Fin 4) : 0 < ![P.L.u,P.L.v,m.t,q.t] i :=
    P.L.up.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : P.L.Q.eval (![P.L.u,P.L.v,m.t,q.t] i) = 0 := by
    fin_cases i
    · exact P.L.low.zero false true (by decide) (by decide)
    · exact P.L.high.zero false true (by decide) (by decide)
    · exact m.zero false true (by decide) (by decide)
    exact q.zero false true (by decide) (by decide)
  obtain ⟨p,he,hs⟩ := Sheet.divide (m := 1) (P.L.ok.sheet false true) hr.injective hp hz
  have hr' (t : ℝ) : P.L.Q.eval t = (p.coeff 1 * t + p.coeff 0) *
      ((t - P.L.u) * (t - P.L.v) * (t - m.t) * (t - q.t)) ^ 2 := by
    rw [he,eval_mul,eval_pow,eval_nodeProduct,Fin.prod_univ_four]
    have ht : p.eval t = p.coeff 1 * t + p.coeff 0 := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hs.degree]
      simp only [eval_add,eval_mul,eval_C,eval_X]
    rw [ht,mul_comm]
    rfl
  refine ⟨p.coeff 1,p.coeff 0,hs.affine 1,hs.affine 0,?_,hr'⟩
  have hq := P.q_pos
  rw [hr'] at hq
  exact pos_of_mul_pos_left hq (sq_nonneg _)

end Pair

end
end SPR.N9.Bend

