import SPR.N8.Stack.Chords
import SPR.N8.Stack.Peaks
import SPR.N8.Stack.Start
import SPR.N8.Stack.EndOrder
import SPR.N8.Stack.Top

/-!
# All observations from a single regular witness
-/

namespace SPR.N8.Stack

open Polynomial

noncomputable section

open General General.RadiusBound Middle Chord View Central

/-- An octic contributes the left width times the frequency variable. -/
theorem full_width {D : ℝ[X]} (hw : Width D) (hd : D.natDegree ≤ 3) : Width (X*D) := by
  refine ⟨(natDegree_mul_le.trans ?_),?_,?_⟩
  · rw [natDegree_X]
    omega
  · rintro (_|n)
    · simp
    rw [coeff_X_mul]
    exact hw.coeff n
  intro t ht
  rw [eval_mul,eval_X]
  exact mul_pos ht (hw.pos _ ht)

variable {K : Box 8} {W : Witness K} {o : Bool} {a b u v x y : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o a b u v x y)

variable {z w : Fin W.chart.rows} (e : Ends W.chart W.left W.right o y z w)
include R h e

/-- No change of witness or of scale is used between the two end tests. -/
theorem actual : ∃ A : Central.Data, ∃ T : Tail A, starts A.toLayout T.G := by
  let A := place W R h
  let S := View.spectrum K W.poly o false true
  let P := ev o (evenAxis W.poly)
  have hstart : startLoss W.chart o = 0 := by simp [startLoss,h.1,h.2.1]
  have hp : 0 < P.eval 0 := W.positive_at_start _ hstart
  have pn : P ≠ 0 := by intro he; simp [he] at hp
  have he (t : ℝ) : P.eval t = P.leadingCoeff*four A t := by
    rw [(R.four o).factor pn]
    simp only [four,A,place,P,mul_assoc]
  have hg := late_order R h e
  obtain ⟨hw,hj,hl⟩ := last_node R h e
  obtain ⟨hc,hs⟩ := ratios R h
  obtain ⟨hi,hb⟩ := true_peak R h
  obtain ⟨m,hm,hT⟩ := odd R h
  obtain ⟨hq,hv⟩ := upper_values R h
  have hr (t : ℝ) :
      S.eval t+P.leadingCoeff*four A t*(ev o (evenWidth K)).eval t =
        (View.spectrum K W.poly o true true).eval t := by
    rw [← he]
    exact W.even_difference o true t
  have ht (t : ℝ) : S.eval t = (View.spectrum K W.poly o false false).eval t+
      t*(m*third A t)*(D K o).eval t := by
    rw [spectrum_gap,hT]
  have hz (i) (hh : cell W.chart W.left W.right o i = 4) :
      S.eval (W.atNode o i) = W.atNode o i*(m*third A (W.atNode
        o i))*(D K o).eval (W.atNode o i) := by
    have h₀ := W.atNode_zero o i
    dsimp only at h₀
    rw [hh] at h₀
    rw [ht,show (View.spectrum K W.poly o false false).eval (W.atNode o i) = 0 from h₀,zero_add]
  obtain ⟨B,hA,hS⟩ := actual_spectrum W R h
  refine ⟨B,?_⟩
  cases B with
  | mk L Q =>
    change L = A at hA
    change Q = S at hS
    subst L Q
    refine ⟨⟨W.atNode o w,W.band o 5 false,W.band o 4 true,hg,W.band_lt o (by decide),
      W.band_lt o (by decide),A.xk.trans (W.band_lt o (by decide)),hw,hj,hl,jn R h,
      hc,hs,hi,hb,X*D K o,ev o (evenWidth K),full_width (W.odd_width o) (D_degree _ _),
      W.even_width o,m,P.leadingCoeff,hm,((R.four o).top hp A.rp).1,?_,?_,?_,?_,?_,hq,hv⟩,
      start_at R h hg⟩
    · rw [hr]
      exact W.upper_zero_at _ _ (.inr e.2.2.1)
    · intro t ht'
      rw [hr]
      exact W.spectrum_nonneg _ _ _ _ ht'
    · rw [eval_mul,eval_X,mul_left_comm,← mul_assoc]
      exact hz x h.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [eval_mul,eval_X,mul_left_comm,← mul_assoc]
      exact hz y h.2.2.2.2.2.2.2.2.2.2.2.2.1
    · intro t ht'
      rw [ht,eval_mul,eval_X,← mul_assoc,mul_comm _ t]
      exact le_add_of_nonneg_left (W.spectrum_nonneg _ _ _ _ ht')

end
end SPR.N8.Stack
