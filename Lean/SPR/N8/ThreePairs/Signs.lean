import SPR.N8.Orientation.Signs
import SPR.N8.Orientation.Bands

/-!
# Positive middle values of the upper even endpoint

The four-root factorization and positivity at zero fix the sign
between the second and third upper-even roots. The weak even sign at
a contact is read without dropping the physical factor.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (W : Witness K) (d : Bool)

theorem weak_even (i : Fin W.chart.rows) :
    Signed (quadrantEvenNegative (cell W.chart W.left W.right d i))
      ((ev d (evenAxis W.poly)).eval (W.atNode d i)) := by
  let j := idx d i
  have h : Signed (quadrantEvenNegative (W.chart.cell W.left W.right j))
      ((evenAxis W.poly).eval (W.raw j)) := by
    have hh := (W.actual.signed_axes W.stable W.failed W.cert j).1
    by_cases hz : W.poly.coeff 0 = 0
    · rw [evenAxis_eval_zero_case hz]
      exact Signed.pos_mul (W.raw_pos j) hh
    · rw [comparisonEven,if_neg hz] at hh
      exact hh
  rw [cell,turn_even d (W.raw_cell_lt _)]
  cases d
  · exact h
  · have hd : (evenAxis W.poly).natDegree ≤ 4 := evenAxis_degree_le (natDegree_numeratorPoly_le _)
    change Signed _ (((evenAxis W.poly).reflect 4).eval (W.raw j)⁻¹)
    rw [reflected hd (W.raw_pos j)]
    exact Signed.pos_mul (pow_pos (inv_pos.mpr (W.raw_pos j)) 4) h

/-- The second positive gap of either even end in either orientation. -/
theorem even_middle (e : Bool) {x : ℝ} (hl : W.band d 2 e < x) (hr : x < W.band d 4 e) :
    0 < (E K d e).eval x := by
  let P := E K d e
  let r : Fin 4 → ℝ := ![W.band d 0 e,W.band d 2 e,W.band d 4 e,W.band d 6 e]
  have hm : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact W.band_lt d (show rootIndex 0 e < rootIndex 2 e by cases e <;> decide)
    · exact W.band_lt d (show rootIndex 2 e < rootIndex 4 e by cases e <;> decide)
    · exact W.band_lt d (show rootIndex 4 e < rootIndex 6 e by cases e <;> decide)
  have hz : ∀ i, P.eval (r i) = 0 := by
    intro i
    fin_cases i
    · exact W.band_even_zero d 0 e (by decide)
    · exact W.band_even_zero d 2 e (by decide)
    · exact W.band_even_zero d 4 e (by decide)
    · exact W.band_even_zero d 6 e (by decide)
  have h₀ : 0 < P.eval 0 := E_zero W.stable _ _
  have hn : P ≠ 0 := by intro h; simp [h] at h₀
  have hd : P.natDegree ≤ 4 := ev_degree d (end_degree K _).1
  have he (t : ℝ) :
      P.eval t = P.leadingCoeff * ((t-r 0)*(t-r 1)*(t-r 2)*(t-r 3)) := by
    conv_lhs => rw [factor_of_distinct_roots hn hd _ hm.injective hz,Fin.prod_univ_four]
    simp only [eval_mul,eval_sub,eval_X,eval_C]
  have hp (i : Fin 4) : 0 < r i := lt_of_lt_of_le (W.band_pos d 0 e) (hm.monotone (Fin.zero_le i))
  have hlead : 0 < P.leadingCoeff := by
    rw [he] at h₀
    simp only [zero_sub,neg_neg,mul_neg,neg_mul] at h₀
    exact pos_of_mul_pos_left h₀
      (mul_nonneg (mul_nonneg (mul_nonneg (hp 0).le (hp 1).le) (hp 2).le) (hp 3).le)
  have h₁ : r 1 < x := hl
  have h₂ : x < r 2 := hr
  change 0 < P.eval x
  rw [he, mul_assoc ((x-r 0)*(x-r 1))]
  exact mul_pos hlead (mul_pos
    (mul_pos (sub_pos.mpr ((hm (show 0 < (1 : Fin 4) by decide)).trans h₁)) (sub_pos.mpr h₁))
    (mul_pos_of_neg_of_neg (sub_neg.mpr h₂)
      (sub_neg.mpr (h₂.trans (hm (show (2 : Fin 4) < 3 by decide))))))

end
end SPR.N8.Witness
