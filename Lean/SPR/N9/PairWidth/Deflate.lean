import SPR.N9.PairWidth.Kernel

/-!
# Positive Newton division with a fixed remote pole
-/
namespace SPR.N9.PairWidth
noncomputable section

open Polynomial SecPair PairJet

namespace PositiveCoeffs
variable {D : ℝ[X]}

theorem pole {N x : ℝ} (h : PositiveCoeffs D) (hx : 0 ≤ x)
    (hxN : x < N) (hd : 0 < D.eval x) :
    ∃ (r : ℝ) (E : ℝ[X]), 0 < r ∧ PositiveCoeffs E ∧ (∀ z, 0 ≤ z → 0 < E.eval z) ∧
      ∀ t, D.eval t = (N-t)*r + (t-x)*E.eval t := by
  obtain ⟨T,he,ht,_⟩ := h.split hx
  let r := D.eval x/(N-x)
  have hr : 0 < r := div_pos hd (sub_pos.mpr hxN)
  refine ⟨r,T+C r,hr,?_,?_,?_⟩
  · intro i
    rw [coeff_add,coeff_C]
    split
    · exact add_nonneg (ht i) hr.le
    · exact add_nonneg (ht i) le_rfl
  · intro z hz
    rw [eval_add,eval_C]
    exact add_pos_of_nonneg_of_pos (ht.eval hz) hr
  · intro t
    have hv := congrArg (fun p : ℝ[X] => p.eval t) he
    simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X] at hv ⊢
    have hk : r*(N-x) = D.eval x := div_mul_cancel₀ _ (sub_pos.mpr hxN).ne'
    linarith only [hk,hv]

/-- All three coefficients are strictly positive, as is the remainder at zero. -/
theorem three {N u v w : ℝ} (h : PositiveCoeffs D)
    (hu : 0 ≤ u) (hv : u < v) (hw : v < w) (hn : w < N) (hd : 0 < D.eval u) :
    ∃ (a b c : ℝ) (R : ℝ[X]), 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < R.eval 0 ∧
      ∀ t, D.eval t = (N-t)*(a+(t-u)*(b+(t-v)*c)) + (t-u)*(t-v)*(t-w)*R.eval t := by
  obtain ⟨a,T,ha,ht,hp,h₁⟩ := h.pole hu (hv.trans (hw.trans hn)) hd
  have hy := hu.trans hv.le
  have hz := hy.trans hw.le
  obtain ⟨b,U,hb,hs,hq,h₂⟩ := ht.pole hy (hw.trans hn) (hp _ hy)
  obtain ⟨c,R,hc,_,hr,h₃⟩ := hs.pole hz hn (hq _ hz)
  refine ⟨a,b,c,R,ha,hb,hc,hr _ le_rfl,fun t => ?_⟩
  rw [h₁,h₂,h₃]
  ring

end PositiveCoeffs

end
end SPR.N9.PairWidth
