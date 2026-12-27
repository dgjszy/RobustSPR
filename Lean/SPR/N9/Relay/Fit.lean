import SPR.N9.Relay.Axis

/-!
# All three readings of the same nonnegative polynomial with four contacts
-/

namespace SPR.N9.Relay

noncomputable section


open Polynomial Ratio SPR.General.RadiusBound

structure Fit (p : ℝ[X]) (r m s v w : ℝ) : Prop where
  first : r * slope p = m - 2 * p.eval 0 * s
  read : p.eval r = (p.eval 0 + m) * v^2
  high : m * w^2 = r^9 * p.coeff 9

variable {p : ℝ[X]} {a b c d r : ℝ}

theorem regular (hs : Sheet p 9) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (ha' : p.eval a = 0) (hb' : p.eval b = 0)
    (hc' : p.eval c = 0) (hd' : p.eval d = 0) :
    ∃ q : ℝ[X], p = (quad a b c d) ^ 2 * q ∧ q.natDegree ≤ 1 ∧ p.coeff 9 = q.coeff 1 := by
  have hm := quartet hab hbc hcd
  have hp (i : Fin 4) : 0 < ![a,b,c,d] i := ha.trans_le (hm.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : p.eval (![a,b,c,d] i) = 0 := by
    fin_cases i
    · exact ha'
    · exact hb'
    · exact hc'
    exact hd'
  obtain ⟨q,hq,ht⟩ := Sheet.divide (m := 1) hs hm.injective hp hz
  have he : p = (quad a b c d) ^ 2 * q := by
    simpa only [quad,nodeProduct,Fin.prod_univ_four] using! hq
  refine ⟨q,he,ht.degree,?_⟩
  have hh := (Quintic.Terms.four a b c d).degree
  change (quad a b c d).natDegree ≤ 4 at hh
  have hm := natDegree_mul_le.trans (Nat.add_le_add hh hh)
  rw [he,sq,coeff_mul_add_eq_of_natDegree_le hm ht.degree,
    coeff_mul_add_eq_of_natDegree_le hh hh,quad_top,one_mul,one_mul]

theorem apply_fit {q : ℝ[X]} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : p = (quad a b c d) ^ 2 * q) (hq : q.natDegree ≤ 1) (ht : p.coeff 9 = q.coeff 1) (r : ℝ) :
    Fit p r (r*p.coeff 9*(W a b c d)^2)
      (S (r/d) (r/c) (r/b) (r/a)) (V (r/d) (r/c) (r/b) (r/a)) (W (r/d) (r/c) (r/b) (r/a)) := by
  have h₀ : p.eval 0 = (W a b c d) ^ 2 * q.eval 0 := by rw [he,eval_mul,eval_pow,quad_zero]
  constructor
  · have hh := quad_slope ha hb hc hd r
    rw [h₀,ht,he,sq,slope_mul,slope_mul,eval_mul,quad_zero,slope_eq q]
    linear_combination 2 * W a b c d * q.eval 0 * hh
  · have hy : q.eval r = r*q.coeff 1 + q.eval 0 := by
      conv => lhs; rw [eq_X_add_C_of_natDegree_le_one hq]
      simp only [eval_mul,eval_add,eval_C,eval_X,coeff_zero_eq_eval_zero,mul_comm]
    rw [h₀,ht,he,eval_mul,eval_pow,quad_eval ha hb hc hd,hy]
    ring
  · unfold W
    field_simp

end
end SPR.N9.Relay

