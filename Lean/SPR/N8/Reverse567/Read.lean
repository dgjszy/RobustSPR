import SPR.N8.Reverse567.Normalize
import SPR.N8.Reverse567.Widths

/-!
# Pass from an actual reciprocal witness to the nine physical equations
-/

namespace SPR.N8.Reverse567

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K}
  {z a b u v x y p q : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right z a b u v x y p q)

theorem originZero (K : Box 8) : (ev true (evenWidth K)).coeff 0 = 0 := by
  simp only [ev,↓reduceIte,coeff_reflect,revAt_zero]
  exact coeff_eq_zero_of_natDegree_lt ((evenWidth_degree K).trans_lt (by decide))

/-- One common frame witnesses all nine equations and both widths. -/
theorem read : ∃ B : Frame, B.toLayout = place R h ∧ (∃ m, Origin W B m) ∧ B.Data := by
  obtain ⟨m,hm,hq⟩ := oddAmplitude R h
  obtain ⟨B,hB,M⟩ := normalize R h m hm
  have hs := (amplitudes R h).2.1
  have hb : 0 < base W := leading W false
  have hf := spectrumValue R h M hB hq
  refine ⟨B,hB,⟨m,M⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ hb.ne'
    rw [M.evenWidth,mul_zero,← coeff_zero_eq_eval_zero,originZero]
  · intro t ht
    apply pos_of_mul_pos_right _ hb.le
    rw [M.evenWidth]
    exact (W.even_width true).pos t ht
  · intro t ht
    apply pos_of_mul_pos_right _ hs.le
    rw [M.oddWidth]
    exact mul_pos hm ((W.odd_width true).pos t ht)
  · intro t r ht htr
    apply le_of_mul_le_mul_left _ hs
    rw [M.oddWidth,M.oddWidth]
    exact mul_le_mul_of_nonneg_left ((W.odd_width true).mono ht.le htr.le) hm.le
  · intro t r ht htr
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc,← mul_assoc,M.evenWidth,M.evenWidth]
    exact firstPower (W.even_width true) (originZero K) ht htr
  · intro t r ht htr
    apply le_of_mul_le_mul_left _ hb
    rw [← mul_assoc,← mul_assoc,M.evenWidth,M.evenWidth]
    exact fourthPower (W.even_width true) ht htr
  · intro e o t ht
    apply nonneg_of_mul_nonneg_right _ hs
    rw [hf]
    exact W.spectrum_nonneg _ _ _ _ ht
  all_goals
    apply mul_left_cancel₀ hs.ne'
    rw [hf,mul_zero,hB]
    obtain ⟨h₁,h₂,cz,ca,cb,cu,cv,cx,cy,cp,cq,sz,sa,sb,su,sv,sx,sy,sp,sq⟩ := h
  · have hr := W.atNode_zero true z
    dsimp only at hr
    rw [cz] at hr
    exact hr
  · have hr := W.atNode_zero true a
    dsimp only at hr
    rw [ca] at hr
    exact hr
  · have hr := W.atNode_zero true b
    dsimp only at hr
    rw [cb] at hr
    exact hr
  · have hr := W.atNode_zero true u
    dsimp only at hr
    rw [cu] at hr
    exact hr
  · have hr := W.atNode_zero true v
    dsimp only at hr
    rw [cv] at hr
    exact hr
  · have hr := W.atNode_zero true x
    dsimp only at hr
    rw [cx] at hr
    exact hr
  · have hr := W.atNode_zero true y
    dsimp only at hr
    rw [cy] at hr
    exact hr
  · have hr := W.atNode_zero true p
    dsimp only at hr
    rw [cp] at hr
    exact hr
  · have hr := W.atNode_zero true q
    dsimp only at hr
    rw [cq] at hr
    exact hr

end
end SPR.N8.Reverse567
