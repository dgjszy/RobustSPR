import SPR.N9.Seven.Layout

/-!
# The negative real root and the exact leading coefficient
-/

namespace SPR.N9.Seven

noncomputable section

open Polynomial Bands Ratio Normal
open SPR.N8.Scale44

namespace Frame

variable (L : Frame)

abbrev Pole (g : ℝ) := Opposed.Layout.Form L.Q L.τ L.x L.y L.p g

theorem leading : L.Q.coeff 9 = L.Y.coeff 4 * L.H.coeff 4 := by
  have hd := natDegree_mul_le.trans (Nat.add_le_add (L.ok.deg false) (L.ok.edge false false))
  rw [Q,Data.Q,coeff_add,coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by decide : 4 + 4 < 9)),
    zero_add,mul_assoc,coeff_X_mul,coeff_mul_add_eq_of_natDegree_le (L.ok.deg true)
      (L.ok.edge true false)]

theorem zeroes :
    L.Q.eval L.τ = 0 ∧ L.Q.eval L.x = 0 ∧ L.Q.eval L.y = 0 ∧ L.Q.eval L.p = 0 :=
  ⟨L.first.zero _ _ (by decide) (by decide),L.left.zero _ _ (by decide) (by decide),
    L.right.zero _ _ (by decide) (by decide),L.last.zero _ _ (by decide) (by decide)⟩

theorem saturated : ∃ g, L.Pole g := by
  obtain ⟨hτ,hx,hy,hp⟩ := L.zeroes
  obtain ⟨q,he,hq,ht⟩ := Relay.regular (L.ok.sheet false false) L.first.pos
    (L.τa.trans (L.ab.trans L.bx)) L.xy L.yp hτ hx hy hp
  have hh : 0 < L.Q.eval 0 := by
    simp only [Q,Data.Q,eval_mul,eval_add,eval_X,zero_mul,add_zero]
    exact mul_pos (L.ok.start _) (L.ok.initial _ _)
  rw [Q,he,eval_mul,eval_pow,← coeff_zero_eq_eval_zero] at hh
  have hi := pos_of_mul_pos_right hh (sq_nonneg _)
  have hj : 0 < L.Q.coeff 9 := L.leading.trans_gt (mul_pos (L.ok.lead _) (L.ok.top _ _))
  refine ⟨q.coeff 0 / L.Q.coeff 9,hj,div_pos (by rwa [coeff_zero_eq_eval_zero]) hj,?_⟩
  unfold Q at hj ⊢
  conv => lhs; rw [he,eq_X_add_C_of_natDegree_le_one hq,←ht]
  rw [mul_add (C ((L.D.Q false false).coeff 9)),←map_mul,mul_div_cancel₀ _ hj.ne']

end Frame

end
end SPR.N9.Seven

