import SPR.N8.TailPeak.Stationary

/-!
# The first and second derivative budgets
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

namespace Point

variable (P : Point)

def cost (m : ℝ) := P.G-P.pace m

theorem gp' : 0 < P.G := div_pos P.pos (sub_pos.mpr P.jt)

theorem cost_pos {m : ℝ} (hm : 0 ≤ m) : 0 < P.cost m := by
  unfold cost pace
  linarith only [P.p₀G,hm,P.gap_p,P.ℓp]

theorem index (i : Fin 5) : 0 ≤ 4 - (i.val : ℝ) := by fin_cases i <;> norm_num

theorem balance :
    (∑ i, P.even i P.t * P.cost (4 - i.val)) + (∑ i, P.odd i P.t * (4 - i.val)) ≤
      P.S P.L P.t * (P.G - P.slope) := by
  have hh : (∑ i, P.even i P.t)+(∑ i, P.odd i P.t) ≤ P.S P.L P.t := by
    rw [P.evenSum,P.oddSum]
    linarith only [P.right _ P.pos]
  have h := P.stationary.1
  simp only [cost,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_right hh P.gp'.le]

theorem prices :
    (∑ i, P.even i P.t * P.cost (4 - i.val)) ≤ P.S P.L P.t * (P.G - P.slope) := by
  have he : (∑ i, P.odd i P.t*(P.G-(4-i.val))) ≤ (∑ i, P.odd i P.t)*P.G := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (P.odd_nn i)
    exact sub_le_self _ (by fin_cases i <;> norm_num)
  have hh : (∑ i, P.even i P.t)+(∑ i, P.odd i P.t) ≤ P.S P.L P.t := by
    rw [P.evenSum,P.oddSum]
    linarith only [P.right _ P.pos]
  simp only [cost,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  linarith only [P.stationary.1,he,mul_le_mul_of_nonneg_right hh P.gp'.le]

theorem sg : P.slope ≤ P.G := by
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => mul_nonneg (P.even_nn i) (P.cost_pos (index i)).le)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hn.trans P.prices) P.spos')

theorem bends (hg : 5 / 2 ≤ P.G) :
    P.S P.L P.t * P.curve ≤ ∑ i, P.even i P.t * P.bend (4 - i.val) := by
  have h : ∑ i, P.odd i P.t*((4-i.val)*(5-i.val-2*P.G)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    exact mul_nonpos_of_nonneg_of_nonpos (P.odd_nn i)
      (mul_nonpos_of_nonneg_of_nonpos (by fin_cases i <;> norm_num)
        (by linarith only [hg,Nat.cast_nonneg (α := ℝ) i.val]))
  linarith only [P.stationary.2,h]

end Point

end
end SPR.N8.TailPeak
