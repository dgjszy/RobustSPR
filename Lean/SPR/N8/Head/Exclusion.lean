import SPR.N8.Head.Widths
import SPR.N8.Head.AtRoot
import SPR.N8.Head.First
import SPR.N8.Head.Pattern
import SPR.N8.ThreePairs.Pattern

/-!
# Excluding 0112233 on a physical witness

The same upper spectrum yields a fourth-degree residual on both chords.
The contact in cell zero is used only to read the lower even endpoint
at a single frequency. No further condition is imposed on the other rows.
-/

namespace SPR.N8.Witness

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} (W : Witness K) (d : Bool)

theorem first_row (i : Fin W.chart.rows) (hc : cell W.chart W.left W.right d i = 1) :
    let t := W.atNode d i
    let P := ev d (evenAxis W.poly)
    let Q := od d (oddAxis W.poly)
    0 < Q.eval t ∧
      P.eval t * (E K d true).eval t + t * Q.eval t * (H K d false).eval t = 0 ∧
      (View.spectrum K W.poly d true true).eval t = t * Q.eval t * (D K d).eval t := by
  have h₁ := W.weak_odd d i
  rw [hc] at h₁
  have hz : (View.spectrum K W.poly d true false).eval (W.atNode d i) = 0 := by
    have h := W.atNode_zero d i
    dsimp only at h
    rw [hc] at h
    exact h
  refine ⟨h₁,?_,?_⟩
  · simpa only [View.spectrum,eval_add,eval_mul,eval_X] using hz
  · rw [spectrum_gap,hz,zero_add]

theorem head_negative (t : Fin W.chart.rows) (ct : cell W.chart W.left W.right d t = 0)
    (st : source W.chart W.left W.right d t = 1) :
    (E K d false).eval (W.atNode d t) < 0 := by
  have ht := W.atNode_pos d t
  have hh := W.actual_odd d t
  have hp := W.weak_even d t
  have hq := W.weak_odd d t
  rw [ct,st] at hh
  rw [ct] at hp hq
  have hz : (View.spectrum K W.poly d false false).eval (W.atNode d t) = 0 := by
    have h := W.atNode_zero d t
    dsimp only at h
    rw [ct] at h
    exact h
  rw [View.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at hz
  have h₁ : 0 < (ev d (evenAxis W.poly)).eval (W.atNode d t) := hp
  have h₂ : 0 < (od d (oddAxis W.poly)).eval (W.atNode d t) := hq
  have h₃ : 0 < (H K d false).eval (W.atNode d t) := hh
  exact neg_of_mul_neg_right ((eq_neg_of_add_eq_zero_left hz).trans_lt
    (neg_neg_of_pos (mul_pos (mul_pos ht h₂) h₃))) h₁.le

/-- The actual seven-row obstruction with a cell-zero head. -/
theorem no_head (t a b u v x y : Fin W.chart.rows) :
    ¬ Head.Pattern W.chart W.left W.right d t a b u v x y := by
  intro h
  have R : W.Regular := ⟨h.1,h.2.1⟩
  have z := R.head_layout h
  dsimp only at z
  obtain ⟨lo,hi,hta,_,_,huv,_,_,ct,ca,cb,cu,cv,cx,cy,st,sa,sb,_,_,sx,sy⟩ := h
  let f := W.atNode d
  let g := R.root d
  let S := View.spectrum K W.poly d true true
  let P := ev d (evenAxis W.poly)
  let Q := od d (oddAxis W.poly)
  have hd : Q.natDegree ≤ 3 := od_degree _ (oddAxis_degree_le (natDegree_numeratorPoly_le _))
  have hstart : startLoss W.chart d = 0 := by simp [startLoss,lo,hi]
  have hs : S.natDegree ≤ 8 := (Nat.le_add_right _ _).trans (W.spectrum_degree d true true)
  have hm := W.atNode_mono d
  have hR := W.ray d true true hstart
  obtain ⟨J,hJ⟩ := Head.extract hR hs (W.atNode_pos d u) (hm huv)
    (W.upper_zero_at d u (Or.inl cu)) (W.upper_zero_at d v (Or.inl cv))
  obtain ⟨qa,ea,ha⟩ := W.first_row d a ca
  obtain ⟨qb,eb,hb⟩ := W.first_row d b cb
  have ga : 0 < (H K d false).eval (f a) := by
    have hh := W.actual_odd d a
    rw [ca,sa] at hh
    exact hh
  have gb : (H K d false).eval (f b) < 0 := by
    have hh := W.actual_odd d b
    rw [cb,sb] at hh
    exact hh
  have c₁ := R.root_odd d 1 rfl
  have c₂ := R.root_odd d 3 rfl
  have c₃ := R.root_odd d 5 rfl
  obtain ⟨he,hu⟩ := Head.early_bounds z (R.four d) hd c₁ c₂ c₃ ea eb ha hb qa qb ga gb
    (W.odd_width d) hJ
  obtain ⟨hp,hqx,ex⟩ := W.third_cell d x cx
  obtain ⟨_,hqy,ey⟩ := W.third_cell d y cy
  have hy := z.ym.trans z.mg
  have hf := W.even_middle d true (z.fv.trans z.vx) (z.xy.trans hy)
  have gx : (H K d true).eval (f x) < 0 := by
    have hh := W.actual_odd d x
    rw [cx,sx] at hh
    exact hh
  have gy : 0 < (H K d true).eval (f y) := by
    have hh := W.actual_odd d y
    rw [cy,sy] at hh
    exact hh
  have ee (w : ℝ) : S.eval w =
      P.eval w * (E K d true).eval w + w * Q.eval w * (H K d true).eval w := by
    simp only [S,View.spectrum,P,Q,eval_add,eval_mul,eval_X]
  obtain ⟨hx,hd'⟩ := Chord.two_factors z.order hd c₁ c₂ c₃ (W.atNode_pos d x) ex ey ee
    (hR.nonneg _ (W.atNode_pos d y).le) hp hf hqx hqy gx gy
  have hl := Head.late hJ z.first z.uv z.vx
    (z.ra.trans (z.ab.trans (z.bc.trans z.cx))) z.xy hy z.gj hx hd'
  have h₁ : S.eval (g 1) = P.eval (g 1) * (E K d true).eval (g 1) := by
    rw [ee,c₁,mul_zero,zero_mul,add_zero]
  have h₂ := Head.at_root z (R.four d) (W.positive_at_start _ hstart) hJ
    (W.spectrum_top _ _ _) h₁ he hl
  obtain ⟨h₃,h₄⟩ := z.odd gb
  have h₅ := z.even (W.atNode_pos d t) (hm hta) (W.head_negative d t ct st)
  exact Head.lengths (sub_pos.mpr z.bc) (sub_lt_sub_left z.fb _) (sub_lt_sub_left z.af _)
    (sub_pos.mpr z.cu) (sub_lt_sub_right z.uv _) (sub_lt_sub_right z.vk _)
    (sub_lt_sub_right (W.band_lt d (by decide)) _) hu h₂ h₃ h₄ h₅

end
end SPR.N8.Witness
