import SPR.N8.Vertical.Place
import SPR.N8.Vertical.Sheets

/-!
# Sign of the weak cubic and of the reversed width at the origin
-/

namespace SPR.N8.Vertical

open Polynomial

noncomputable section

open General General.RadiusBound View

variable {K : Box 8} {W : Witness K} {a b u v w y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right a b u v w y)

theorem zero (K : Box 8) : (ev true (evenWidth K)).eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  simp [ev,coeff_reflect,coeff_eq_zero_of_natDegree_lt ((evenWidth_degree K).trans_lt
    (by decide : 3 < 4))]

theorem odd :
    ∃ k : ℝ, 0 < k ∧ ∀ t, (od true (oddAxis W.poly)).eval t = k * third (place R h) t := by
  let A := place R h
  let Q := od true (oddAxis W.poly)
  have qa : Q.eval A.a < 0 := (W.second_row true a h.2.2.2.2.2.2.2.1).2.1
  have hq : Q ≠ 0 := by intro hz; simp [hz] at qa
  have hQ (t : ℝ) : Q.eval t = -Q.leadingCoeff * third A t := by
    let f : Fin 3 → ℝ := ![A.i,A.s,A.h]
    have hm : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact R.root_mono true (by decide : (1 : Fin 7) < 3)
      · exact R.root_mono true (by decide : (3 : Fin 7) < 5)
    have hz (i : Fin 3) : Q.eval (f i) = 0 := by
      fin_cases i
      · exact R.root_odd true 1 rfl
      · exact R.root_odd true 3 rfl
      · exact R.root_odd true 5 rfl
    have hd : Q.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
    conv_lhs => rw [factor_of_distinct_roots hq hd _ hm.injective hz,Fin.prod_univ_three]
    simp [f,third]
    ring
  refine ⟨_,?_,hQ⟩
  have he := A.ac.trans (A.cv.trans A.vs)
  have hs : third A A.a < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr A.ia) (sub_pos.mpr he))
    (sub_pos.mpr (he.trans (A.sd.trans A.dh)))
  rw [hQ] at qa
  exact pos_of_mul_neg_left qa hs.le

end
end SPR.N8.Vertical
