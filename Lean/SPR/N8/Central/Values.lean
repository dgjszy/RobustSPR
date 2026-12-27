import SPR.N8.Head.Widths
import SPR.N8.Central.Placement
import SPR.N8.Central.Readings

/-!
# Reading the two products off the actual quartic

At zero and the middle odd crossing only the even product survives.
At the larger of r and α and at s only the odd product survives.
-/

namespace SPR.N8.Central

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} (W : Witness K) {o : Bool} {a b u v x y : Fin W.chart.rows}

theorem actual_values (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y) :
    let A := place W R h
    let S := View.spectrum K W.poly o false true
    0 < S.coeff 8 ∧ S.eval 0 = S.coeff 8 * evenProduct A 0 ∧
    S.eval A.d = S.coeff 8 * evenProduct A A.d ∧
    ∃ m, S.eval A.e = m * oddProduct A A.e ∧ S.eval A.s = m * oddProduct A A.s := by
  let A := place W R h
  let S := View.spectrum K W.poly o false true
  let P := ev o (evenAxis W.poly)
  let Q := od o (oddAxis W.poly)
  let F := E K o false
  have hstart : startLoss W.chart o = 0 := by simp [startLoss,h.1,h.2.1]
  have hp : 0 < P.eval 0 := W.positive_at_start _ hstart
  have hf : 0 < F.eval 0 := E_zero W.stable _ _
  have pn : P ≠ 0 := by intro he; simp [he] at hp
  have fn : F ≠ 0 := by intro he; simp [he] at hf
  have h₁ := (R.four o).top hp A.rp
  have h₂ := (W.even_four o false).top hf A.αp
  have hs : S.coeff 8 = P.leadingCoeff * F.leadingCoeff := by
    rw [W.spectrum_top,h₁.2,h₂.2]
  have he (t : ℝ) : P.eval t * F.eval t = S.coeff 8 * evenProduct A t := by
    rw [hs,(R.four o).factor pn,(W.even_four o false).factor fn]
    dsimp only [evenProduct,A,place]
    ring
  have hq : Q ≠ 0 := by
    have qa := W.weak_odd o a
    rw [h.2.2.2.2.2.2.2.1] at qa
    intro hz
    exact (show Q.eval A.a < 0 from qa).ne (by simp [hz])
  have hQ (t : ℝ) : Q.eval t = -Q.leadingCoeff * ((A.c-t)*(A.d-t)*(A.j-t)) := by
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
    simp [f]
    ring
  have ht (t : ℝ) : S.eval t =
      P.eval t * F.eval t + t * Q.eval t * (H K o true).eval t := by
    simp only [S,View.spectrum,P,F,Q,eval_add,eval_mul,eval_X]
  have hh (t : ℝ) (hz : P.eval t * F.eval t = 0) :
      S.eval t = Q.leadingCoeff * (H K o true).coeff 3 * oddProduct A t := by
    rw [ht,hz,hQ,W.odd_factor]
    dsimp only [oddProduct,A,place]
    ring
  refine ⟨hs.trans_gt (mul_pos h₁.1 h₂.1),?_,?_,_,hh A.e ?_,hh A.s ?_⟩
  · rw [ht,he,zero_mul,zero_mul,add_zero]
  · rw [ht,he,hQ,sub_self,mul_zero,zero_mul,mul_zero,mul_zero,zero_mul,add_zero]
  · unfold Layout.e
    rcases max_choice A.r A.α with h|h
    · rw [h,show P.eval A.r = 0 from (R.four o).first,zero_mul]
    · rw [h,show F.eval A.α = 0 from (W.even_four o false).first,mul_zero]
  · rw [show P.eval A.s = 0 from (R.four o).second,zero_mul]

end
end SPR.N8.Central
