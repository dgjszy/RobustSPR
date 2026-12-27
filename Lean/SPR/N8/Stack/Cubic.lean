import SPR.N8.Stack.Tail

/-!
# The weak odd amplitude in either orientation
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View Central

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y)

theorem odd :
    ∃ k : ℝ, 0 < k ∧ ∀ t, (od o (oddAxis W.poly)).eval t = k * third (place W R h) t := by
  let A := place W R h
  let Q := od o (oddAxis W.poly)
  have qa : Q.eval A.a < 0 := (W.second_row o a h.2.2.2.2.2.2.2.1).2.1
  have hq : Q ≠ 0 := by intro hz; simp [hz] at qa
  have hQ (t : ℝ) : Q.eval t = -Q.leadingCoeff * third A t := by
    let f : Fin 3 → ℝ := ![A.c,A.d,A.j]
    have hm : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      fin_cases i
      · exact R.root_mono o (by decide : (1 : Fin 7) < 3)
      · exact R.root_mono o (by decide : (3 : Fin 7) < 5)
    have hz (i : Fin 3) : Q.eval (f i) = 0 := by
      fin_cases i
      · exact R.root_odd o 1 rfl
      · exact R.root_odd o 3 rfl
      · exact R.root_odd o 5 rfl
    have hd : Q.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
    conv_lhs => rw [factor_of_distinct_roots hq hd _ hm.injective hz,Fin.prod_univ_three]
    simp [f,third]
    ring
  refine ⟨_,?_,hQ⟩
  have he := A.ab.trans A.bd
  have hs : third A A.a < 0 := mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr A.ca) (sub_pos.mpr he))
    (sub_pos.mpr (he.trans (A.dx.trans (A.xy.trans (A.yh.trans A.hj)))))
  rw [hQ] at qa
  exact pos_of_mul_neg_left qa hs.le


end
end SPR.N8.Stack
