import SPR.N8.Twin.Factor
import SPR.N9.Ratio.Cubic
import SPR.N9.Quintic.Terms

/-!
# A negative real root and two ordered real pairs on the closed positive axis
-/

namespace SPR.N9.Tilt

open Polynomial SPR.N8.Twin

noncomputable section



open Filter Set Ratio

structure Split (p : ℝ[X]) where
  A : Pair
  B : Pair
  θ : ℝ
  order : A.m ≤ B.m
  tp : 0 < θ
  qp : 0 < p.coeff 5
  equation : ∀ t, p.eval t = p.coeff 5 * (t + θ) * A.val t * B.val t

variable {p : ℝ[X]}

private theorem negative {R : ℝ[X]} (hp0 : 0 < R.coeff 5) (hd : R.natDegree = 5)
    (h₀ : 0 < R.eval 0) : ∃ r : ℝ, r < 0 ∧ R.IsRoot r := by
  let P := R.comp (-X)
  have hp : P.natDegree = 5 := by simp [P, natDegree_comp, hd]
  have hl : P.leadingCoeff = -(R.coeff 5) := by
    dsimp only [P]
    rw [leadingCoeff_comp (by simp), leadingCoeff, hd]
    norm_num
  have hol := P.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp (by rw [hp]; decide)) (hl.trans_le (neg_nonpos.mpr hp0.le))
  obtain ⟨x, hx, hPx⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hol.eventually (eventually_lt_atBot (0 : ℝ)))).exists
  have hneg : R.eval (-x) < 0 := by simpa [P, eval_comp] using hPx
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (neg_nonpos.mpr hx.le) R.continuous.continuousOn
    (show 0 ∈ Icc (R.eval (-x)) (R.eval 0) from ⟨hneg.le, h₀.le⟩)
  exact ⟨r,hr.2.lt_of_ne (by intro e; rw [e] at he; exact h₀.ne' he),he⟩

/-- The two quadratics are allowed to have repeated positive zeros. -/
theorem exists_split (h : Sheet p 5) (hp : 0 < p.coeff 5) (h₀ : 0 < p.eval 0) :
    Nonempty (Split p) := by
  have hd := h.degree.antisymm (le_natDegree_of_ne_zero hp.ne')
  obtain ⟨r,hr,he⟩ := negative hp hd h₀
  obtain ⟨R,hR⟩ := dvd_iff_isRoot.mpr he
  have hn : R ≠ 0 := by intro hz; rw [hR,hz,mul_zero] at h₀; simp at h₀
  have hd' : R.natDegree = 4 := by
    rw [hR,natDegree_mul (monic_X_sub_C r).ne_zero hn,natDegree_X_sub_C] at hd
    omega
  have hm : p.coeff 5 = R.coeff 4 := by
    simpa only [leadingCoeff,hd,hd'] using
      (show p.leadingCoeff = R.leadingCoeff by rw [hR,leadingCoeff_mul,
        (monic_X_sub_C r).leadingCoeff,one_mul])
  have hray : SPR.N8.Early.Ray R := by
    constructor
    · rw [hR,eval_mul,eval_sub,eval_X,eval_C] at h₀
      exact pos_of_mul_pos_right h₀ (sub_pos.mpr hr).le
    intro t ht
    have he' := h.nonneg t ht
    rw [hR,eval_mul,eval_sub,eval_X,eval_C] at he'
    exact nonneg_of_mul_nonneg_right he' (sub_pos.mpr (hr.trans_le ht))
  obtain ⟨A,B,hq⟩ := SPR.N8.Twin.split hd'.le (hm ▸ hp) hray
  rcases le_total A.m B.m with h|h
  · refine ⟨⟨A,B,-r,h,neg_pos.mpr hr,hp,fun t ↦ ?_⟩⟩
    rw [hm,hR,eval_mul,eval_sub,eval_X,eval_C,hq]
    ring
  refine ⟨⟨B,A,-r,h,neg_pos.mpr hr,hp,fun t ↦ ?_⟩⟩
  rw [hm,hR,eval_mul,eval_sub,eval_X,eval_C,hq]
  ring

end
end SPR.N9.Tilt

