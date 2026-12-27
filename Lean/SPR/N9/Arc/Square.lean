import SPR.N9.Arc.Layout

/-!
# Keeping the actual affine factor throughout both chords
-/

namespace SPR.N9.Arc

noncomputable section

open Polynomial Ratio Normal

namespace Layout

variable (L : Layout)

open SPR.General.RadiusBound

def pts : Fin 4 → ℝ := ![L.τ,L.x,L.y,L.w]

structure Line (q : ℝ[X]) : Prop where
  sheet : Sheet q 1
  pos : 0 < q.coeff 0
  factor : L.S = (nodeProduct L.pts)^2 * q

theorem get : ∃ q, L.Line q := by
  have hr : StrictMono L.pts := quartet (L.τb.trans L.bx) L.xy L.yw
  have hp (i : Fin 4) : 0 < L.pts i :=
    L.first.pos.trans_le (hr.monotone (Fin.zero_le i))
  have hz (i : Fin 4) : L.S.eval (L.pts i) = 0 := by
    fin_cases i
    · exact L.first.zero false false (by decide) (by decide)
    · exact L.mid.zero false false (by decide) (by decide)
    · exact L.mid'.zero false false (by decide) (by decide)
    exact L.last.zero false false (by decide) (by decide)
  obtain ⟨q,hq,hs⟩ := Sheet.divide (m := 1) (L.valid.sheet false false) hr.injective hp hz
  refine ⟨q,hs,?_,hq⟩
  have he : 0 < L.S.eval 0 := by
    simp only [S,Data.Q,eval_add,eval_mul,eval_X,zero_mul,add_zero]
    exact mul_pos (L.valid.start _) (L.valid.initial _ _)
  rw [hq,eval_mul,eval_pow] at he
  rw [coeff_zero_eq_eval_zero]
  exact pos_of_mul_pos_right he (sq_nonneg _)

namespace Line

variable {L} {q : ℝ[X]} (h : L.Line q)
include h

theorem at_t (t : ℝ) : q.eval t = q.coeff 1 * t + q.coeff 0 := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h.sheet.degree]
  simp only [eval_add,eval_mul,eval_X,eval_C]

theorem positive {t : ℝ} (ht : 0 < t) : 0 < q.eval t := by
  rw [h.at_t]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (h.sheet.affine 1) ht.le) h.pos

theorem chord {t s : ℝ} (ht : L.τ < t) (hs : t < s) (he : s < L.x) :
    growth t s L.S = 2 * (step t s L.τ + step t s L.x + step t s L.y + step t s L.w) +
      growth t s q := by
  have hx (r : ℝ) (hh : L.τ < r) (hr : r < L.x) (i) : r ≠ L.pts i := by
    fin_cases i
    · exact hh.ne'
    · exact hr.ne
    · exact (hr.trans L.xy).ne
    exact (hr.trans (L.xy.trans L.yw)).ne
  have ha := hx t ht (hs.trans he)
  have hb := hx s (ht.trans hs) he
  have hp := L.first.pos.trans ht
  rw [h.factor,growth_mul (by rw [eval_pow]; exact pow_ne_zero _ (nodes_ne ha))
      (by rw [eval_pow]; exact pow_ne_zero _ (nodes_ne hb))
      (h.positive hp).ne' (h.positive (hp.trans hs)).ne',growth_sq,node_growth ha hb,
    Fin.sum_univ_four]
  rfl

end Line

end Layout

end
end SPR.N9.Arc

