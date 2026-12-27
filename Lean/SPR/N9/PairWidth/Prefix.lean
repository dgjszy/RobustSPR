import SPR.N9.PairWidth.Unique

/-!
# A bound for the true leading amplitude from the same ordinary width
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

/-- The scale s is the ratio of the two actual leading coefficients. -/
theorem prefix_bound {D : ℝ[X]} {N u v w ξ K s n : ℝ} (h : PositiveCoeffs D)
    (hu : 0 < u) (hv : u < v) (hw : v < w) (hn : w < N) (hd : 0 < D.eval u)
    (eq : ∀ x, D.eval x = cubic 0 ξ K x*(N-x)+s*cubic u v w x*(x-n)) :
    s*n < N ∧ ∀ t, w ≤ t → cubic u v w t < cubic 0 ξ K t := by
  obtain ⟨a,b,c,R,ha,hb,hc,hr,he⟩ := h.three hu.le hv hw hn hd
  have hq (x : ℝ) (hx : x ∈ ({u,v,w} : Set ℝ)) :
      cubic 0 ξ K x = a + (x-u)*(b+(x-v)*c) := by
    have hp : x < N := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hv.trans (hw.trans hn)
      · exact hw.trans hn
      · exact hn
    have hz : cubic u v w x = 0 := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> simp [cubic]
    have ht := he x
    change _ = _ + cubic u v w x * _ at ht
    rw [eq,hz,mul_zero,zero_mul,zero_mul,add_zero,add_zero] at ht
    exact mul_left_cancel₀ (sub_pos.mpr hp).ne' ((mul_comm _ _).trans ht)
  have hf := interpolate hv hw hq
  constructor
  · have hk := he 0
    change _ = _ + cubic u v w 0 * _ at hk
    rw [eq,← hf 0] at hk
    have hz : cubic u v w 0 ≠ 0 := by
      have h₁ := hu.trans hv
      have h₂ := h₁.trans hw
      simp [cubic,hu.ne',h₁.ne',h₂.ne']
    have hs : N-s*n = R.eval 0 := by
      apply mul_left_cancel₀ hz
      linarith only [hk]
    exact sub_pos.mp (hs.symm ▸ hr)
  · intro t ht
    apply sub_pos.mp
    rw [hf]
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg
      (sub_nonneg.mpr ((hv.trans hw).le.trans ht)) (add_nonneg hb.le
        (mul_nonneg (sub_nonneg.mpr (hw.le.trans ht)) hc.le)))

end
end SPR.N9.PairWidth
