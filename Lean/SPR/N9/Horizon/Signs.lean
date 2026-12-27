import SPR.N8.Horizontal.Lagrange

/-!
# Six ordered readings of a quintic with one prescribed zero
-/

namespace SPR.N9.Horizon

noncomputable section

open Polynomial

variable {r a b c l z : ℝ}

private theorem five (Q : ℝ[X]) (hd : Q.natDegree ≤ 4) (ht : 0 ≤ Q.coeff 4)
    (ha : r < a) (hc : a < c) (hl : c < l) (hz : l < z)
    (pr : Q.eval r ≤ 0) (pa : 0 ≤ Q.eval a) (pc : Q.eval c < 0)
    (pl : 0 ≤ Q.eval l) (pz : Q.eval z ≤ 0) : False := by
  have h := SPR.N8.Horizontal.leading Q hd ha hc hl hz
  have h₁ := div_nonpos_of_nonpos_of_nonneg pr
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr (ha.trans hc)))
      (sub_neg.mpr (ha.trans (hc.trans hl))))
      (sub_neg.mpr (ha.trans (hc.trans (hl.trans hz))))).le
  have h₂ := div_nonpos_of_nonneg_of_nonpos pa
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (sub_pos.mpr ha) (sub_neg.mpr hc))
      (sub_neg.mpr (hc.trans hl))) (sub_neg.mpr (hc.trans (hl.trans hz)))).le
  have h₃ := div_neg_of_neg_of_pos pc
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg
      (mul_pos (sub_pos.mpr (ha.trans hc)) (sub_pos.mpr hc)) (sub_neg.mpr hl))
      (sub_neg.mpr (hl.trans hz)))
  have h₄ := div_nonpos_of_nonneg_of_nonpos pl
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos (sub_pos.mpr (ha.trans (hc.trans hl)))
      (sub_pos.mpr (hc.trans hl))) (sub_pos.mpr hl)) (sub_neg.mpr hz)).le
  have h₅ := div_nonpos_of_nonpos_of_nonneg pz
    (mul_pos (mul_pos (mul_pos (sub_pos.mpr (ha.trans (hc.trans (hl.trans hz))))
      (sub_pos.mpr (hc.trans (hl.trans hz)))) (sub_pos.mpr (hl.trans hz))) (sub_pos.mpr hz)).le
  linarith only [h,ht,h₁,h₂,h₃,h₄,h₅]

/-- Divide out the third node. The two nonnegative pole readings may vanish. -/
theorem six (P : ℝ[X]) (hd : P.natDegree ≤ 5) (ht : 0 ≤ P.coeff 5)
    (ha : r < a) (hb : a < b) (hc : b < c) (hl : c < l) (hz : l < z)
    (pr : 0 ≤ P.eval r) (pa : P.eval a ≤ 0) (pb : P.eval b = 0) (pc : P.eval c < 0)
    (pl : 0 ≤ P.eval l) (pz : P.eval z ≤ 0) : False := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr pb
  have hn : Q ≠ 0 := by intro e; simp [hQ,e] at pc
  have hd' : Q.natDegree ≤ 4 := by
    rw [hQ,natDegree_mul (X_sub_C_ne_zero _) hn,natDegree_X_sub_C] at hd
    omega
  rw [hQ,mul_comm,show 5 = 4+1 by rfl,coeff_mul_X_sub_C,
    coeff_eq_zero_of_natDegree_lt (hd'.trans_lt (Nat.lt_succ_self _)),zero_mul,sub_zero] at ht
  simp only [hQ,eval_mul,eval_sub,eval_X,eval_C] at pr pa pc pl pz
  apply five Q hd' ht ha (hb.trans hc) hl hz
  · exact nonpos_of_mul_nonneg_right pr (sub_neg.mpr (ha.trans hb))
  · exact nonneg_of_mul_nonpos_right pa (sub_neg.mpr hb)
  · exact neg_of_mul_neg_right pc (sub_pos.mpr hc).le
  · exact nonneg_of_mul_nonneg_right pl (sub_pos.mpr (hc.trans hl))
  exact nonpos_of_mul_nonpos_right pz (sub_pos.mpr (hc.trans (hl.trans hz)))

end
end SPR.N9.Horizon

