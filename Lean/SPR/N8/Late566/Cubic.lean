import SPR.N8.Late566.Peak

/-!
# Two scaled derivatives of a cubic width with arbitrary missing terms
-/

namespace SPR.N8.Late566

noncomputable section

open Polynomial TailPeak

private theorem cubic (P : ℝ[X]) (hd : P.natDegree ≤ 3) (x : ℝ) :
    P.eval x = P.coeff 0 + P.coeff 1 * x + P.coeff 2 * x ^ 2 + P.coeff 3 * x ^ 3 := by
  rw [eval_eq_sum_range' (show P.natDegree < 4 from Nat.lt_succ_of_le hd)]
  simp [Finset.sum_range_succ]

/-- k is the scaled first derivative minus two. No cubic coefficient is
required to be strictly positive. -/
theorem cubicLog {P : ℝ[X]} (hd : P.natDegree ≤ 3) (hn : ∀ i, 0 ≤ P.coeff i)
    {t : ℝ} (ht : 0 < t) (hp : 0 < P.eval t) :
    ∃ k b : ℝ, k ≤ 1 ∧ k ^ 2 + 2 * k ≤ b ∧ Log t (fun x => P.eval x) (k + 2) b := by
  let u := P.coeff 1 * t + 2 * P.coeff 2 * t ^ 2 + 3 * P.coeff 3 * t ^ 3
  let v := 2 * P.coeff 2 * t ^ 2 + 6 * P.coeff 3 * t ^ 3
  have h₀ : 0 ≤ P.coeff 1 * t := mul_nonneg (hn 1) ht.le
  have h₁ : 0 ≤ P.coeff 2 * t ^ 2 := mul_nonneg (hn 2) (sq_nonneg _)
  have hl : u ≤ 3 * P.eval t := by
    unfold u
    linarith only [cubic P hd t, hn 0, h₀, h₁]
  have hh : v ≤ 2 * u := by
    unfold u v
    linarith only [h₀, h₁]
  refine ⟨u / P.eval t - 2, (u / P.eval t) ^ 2 - v / P.eval t, ?_, ?_, ?_⟩
  · linarith only [(div_le_iff₀ hp).mpr hl]
  · have he := div_le_div_of_nonneg_right hh hp.le
    rw [mul_div_assoc] at he
    linarith only [he]
  · rw [sub_add_cancel]
    unfold Log
    rw [mul_div_cancel₀ _ hp.ne', sub_sub_cancel, mul_div_cancel₀ _ hp.ne']
    refine ⟨fun _ => P.coeff 3 * t ^ 3, continuous_const, fun x => ?_⟩
    dsimp only [u, v]
    rw [cubic P hd, cubic P hd]
    ring

end
end SPR.N8.Late566
