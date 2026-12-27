import SPR.N8.Middle.Pattern
import SPR.N8.Middle.Chords
import SPR.N8.Orientation.OddGap
import SPR.N8.ThreePairs.Signs
import SPR.N8.Early.Pattern

/-!
# Exclusion of 223344 followed by 7

Use the actual corner at each contact. The common lower-even upper-odd
spectrum has three specified double zeros and supplies the same quotient
on both chords. The 22 tangencies use the physical even width, which
may have degree four in the reversed reading.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View Middle

noncomputable section

variable {K : Box 8} (W : Witness K) (d : Bool)

/-- Moving only the even end at a fixed odd end. -/
theorem even_difference (o : Bool) (t : ℝ) :
    (View.spectrum K W.poly d false o).eval t +
      (ev d (evenAxis W.poly)).eval t * (ev d (evenWidth K)).eval t =
        (View.spectrum K W.poly d true o).eval t := by
  rw [← even_gap]
  simp only [View.spectrum,eval_add,eval_mul,eval_sub]
  ring

theorem fourth_row (i : Fin W.chart.rows) (hc : cell W.chart W.left W.right d i = 4) :
    let t := W.atNode d i
    let P := ev d (evenAxis W.poly)
    let Q := od d (oddAxis W.poly)
    0 < Q.eval t ∧ 0 < (View.spectrum K W.poly d false true).eval t ∧
      P.eval t * (E K d false).eval t + t * Q.eval t * (H K d false).eval t = 0 := by
  have he : (View.spectrum K W.poly d false false).eval (W.atNode d i) = 0 := by
    have h := W.atNode_zero d i
    dsimp only at h
    rw [hc] at h
    exact h
  have hq : 0 < (od d (oddAxis W.poly)).eval (W.atNode d i) := by
    have h := W.weak_odd d i
    rw [hc] at h
    exact h
  have ht := W.atNode_pos d i
  refine ⟨hq,?_,?_⟩
  · rw [spectrum_gap,he,zero_add]
    exact mul_pos (mul_pos ht hq) (W.odd_gap_pos d ht)
  · simpa only [View.spectrum,eval_add,eval_mul,eval_X] using he

theorem second_row (i : Fin W.chart.rows) (hc : cell W.chart W.left W.right d i = 2) :
    let t := W.atNode d i
    let P := ev d (evenAxis W.poly)
    let Q := od d (oddAxis W.poly)
    P.eval t < 0 ∧ Q.eval t < 0 ∧
      (View.spectrum K W.poly d false true).eval t + P.eval t * (ev d (evenWidth K)).eval t = 0 ∧
      P.eval t * (E K d true).eval t + t * Q.eval t * (H K d true).eval t = 0 := by
  have hp := W.weak_even d i
  have hq := W.weak_odd d i
  rw [hc] at hp hq
  have hz := W.upper_zero_at d i (Or.inl hc)
  refine ⟨hp,hq,(W.even_difference d true _).trans hz,?_⟩
  simpa only [View.spectrum,eval_add,eval_mul,eval_X] using hz

/-- The middle three pairs and a later cell-seven row are impossible. -/
theorem no_middle (u v x y p q w : Fin W.chart.rows) :
    ¬ Middle.Pattern W.chart W.left W.right d u v x y p q w := by
  intro h
  have R : W.Regular := ⟨h.1,h.2.1⟩
  have b := R.middle_path h
  dsimp only at b
  obtain ⟨lo,hi,_,_,xy,yp,pq,qw,cu,cv,cx,cy,cp,cq,cw,su,sv,_,_,sp,sq,_⟩ := h
  let f := W.atNode d
  let g := R.root d
  let S := View.spectrum K W.poly d false true
  let P := ev d (evenAxis W.poly)
  let Q := od d (oddAxis W.poly)
  have hp : Four P (g 0) (g 2) (g 4) (g 6) :=
    ⟨ev_degree _ (evenAxis_degree_le (natDegree_numeratorPoly_le _)),
      R.root_mono _ (by decide),R.root_mono _ (by decide),R.root_mono _ (by decide),
      R.root_even _ _ (by decide),R.root_even _ _ (by decide),
      R.root_even _ _ (by decide),R.root_even _ _ (by decide)⟩
  have hq : Q.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  have hstart : startLoss W.chart d = 0 := by simp [startLoss,lo,hi]
  have hs : S.natDegree ≤ 8 := (Nat.le_add_right _ _).trans (W.spectrum_degree d false true)
  have hz (i : Fin W.chart.rows) (ci : cell W.chart W.left W.right d i = 3 ∨
      cell W.chart W.left W.right d i = 7) : S.eval (f i) = 0 := by
    have he := W.atNode_zero d i
    dsimp only at he
    rcases ci with h | h <;> rw [h] at he <;> exact he
  have hm := W.atNode_mono d
  obtain ⟨L,hl⟩ := quotient (W.ray d false true hstart) hs (W.atNode_pos d x) (hm xy)
    (hm (yp.trans (pq.trans qw))) (hz x (Or.inl cx)) (hz y (Or.inl cy)) (hz w (Or.inr cw))
  obtain ⟨pu,qu,zu,eu⟩ := W.second_row d u cu
  obtain ⟨pv,qv,zv,ev'⟩ := W.second_row d v cv
  obtain ⟨qp,hp',ep⟩ := W.fourth_row d p cp
  obtain ⟨qq,hq',eq⟩ := W.fourth_row d q cq
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ S.eval t + P.eval t * (ev d (evenWidth K)).eval t := by
    rw [W.even_difference]
    exact W.spectrum_nonneg _ _ _ _ ht
  have he (t : ℝ) : S.eval t =
      P.eval t * (E K d false).eval t + t * Q.eval t * (H K d true).eval t := by
    simp only [S,View.spectrum,P,Q,eval_add,eval_mul,eval_X]
  apply incompatible b hl hp (W.even_width d) pu pv zu zv hn hp' hq'
  · apply early_ratio b (W.even_width d) hq (R.root_odd d 1 rfl) (R.root_odd d 3 rfl)
      (R.root_odd d 5 rfl) eu ev' zu zv _ _ qu qv
    · have hh := W.actual_odd d u
      rw [cu,su] at hh
      exact hh
    · have hh := W.actual_odd d v
      rw [cv,sv] at hh
      exact hh
  · apply late_ratio b hp ep eq (he _) (he _) _ _ qp qq _ hq'
    · have hh := W.actual_odd d p
      rw [cp,sp] at hh
      exact hh
    · have hh := W.actual_odd d q
      rw [cq,sq] at hh
      exact hh
    · exact W.odd_middle d true (b.oy.trans b.yp)
        (((b.pq.trans b.qh).trans_le b.ho).trans (W.band_lt d (by decide)))

end
end SPR.N8.Witness
