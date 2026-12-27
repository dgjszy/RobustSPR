import SPR.N8.Orientation.Bands

/-!
# Upper odd sign on the second gap and strict odd width

The three physical crossings and negative cubic coefficient give the
sign between the second and third odd roots. The strict width relies
only on failure with one fixed parity already excluded.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (W : Witness K) (d : Bool)

include W in
theorem odd_gap_pos {x : ℝ} (hx : 0 < x) : 0 < (D K d).eval x := by
  cases d
  · exact (parity_widths_pos W.stable W.failed hx).2
  · have hi := inv_pos.mpr hx
    have hh := reflected (oddWidth_degree K) hi
    rw [inv_inv] at hh
    exact hh.trans_gt (mul_pos (pow_pos hx _) (parity_widths_pos W.stable W.failed hi).2)

theorem odd_middle (o : Bool) {x : ℝ} (hl : W.band d 3 o < x) (hr : x < W.band d 5 o) :
    0 < (H K d o).eval x := by
  let P := H K d o
  let r : Fin 3 → ℝ := ![W.band d 1 o,W.band d 3 o,W.band d 5 o]
  have hm : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact W.band_lt d (show rootIndex 1 o < rootIndex 3 o by cases o <;> decide)
    · exact W.band_lt d (show rootIndex 3 o < rootIndex 5 o by cases o <;> decide)
  have hz : ∀ i, P.eval (r i) = 0 := by
    intro i
    fin_cases i
    · exact W.band_odd_zero d 1 o (by decide)
    · exact W.band_odd_zero d 3 o (by decide)
    · exact W.band_odd_zero d 5 o (by decide)
  have hc : P.coeff 3 < 0 := H_top _ _ W.stable _
  have hn : P ≠ 0 := by intro h; simp [h] at hc
  have hd : P.natDegree ≤ 3 := H_degree _ _ _
  have he : P.natDegree = 3 := hd.antisymm (le_natDegree_of_ne_zero hc.ne)
  have hp : P.leadingCoeff < 0 := by rw [leadingCoeff,he]; exact hc
  have h₁ : r 1 < x := hl
  have h₂ : x < r 2 := hr
  change 0 < P.eval x
  conv_rhs => rw [factor_of_distinct_roots hn hd _ hm.injective hz,Fin.prod_univ_three]
  simp only [eval_mul,eval_sub,eval_X,eval_C]
  exact mul_pos_of_neg_of_neg hp (mul_neg_of_pos_of_neg
    (mul_pos (sub_pos.mpr ((hm (show 0 < (1 : Fin 3) by decide)).trans h₁)) (sub_pos.mpr h₁))
    (sub_neg.mpr h₂))

end
end SPR.N8.Witness
