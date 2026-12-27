import SPR.N8.Recovery.Long

/-!
# The symmetric path prevents loss of both ends

For paths beginning at the first lower odd root the first gap
cannot collapse. Hence the symmetric comparison, after removing X,
has strictly negative constant. In particular the weak even constant
survives even for paths beginning in cell one.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General FullPaths
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- The symmetric comparison with its obligatory boundary factor removed. -/
def dividedL := u.P * u.F * quotient u.base.stable * (u.H true + u.H false) +
    u.Q * u.H true * u.H false * (u.F + u.A)

theorem factor_L : u.L = X * u.dividedL := by
  rw [L,dividedL,u.factor]
  ring

theorem dividedL_neg (hc : u.cuts ∈ additional) (h : u.cuts.1 = 0) :
    u.dividedL.eval 0 < 0 := by
  by_contra! hn
  let z (i : ℕ) := bandPoint (u.s i).witness.stable 1 false
  have hh := of_decide_eq_true (List.all_eq_true.mp extra_checked u.cuts hc)
  have hb (i : ℕ) : FullBounds (u.test .both i) 14 (u.s i).lastRoot (z i) := by
    obtain ⟨R,hR⟩ := (u.live i).saturates (u.s i).witness.stable (u.s i).witness.failed
      (u.s i).witness.cert hh
    have hB := hR.fullBounds
    rw [h] at hB
    exact hB
  have hz : Tendsto z atTop (𝓝 0) := by
    apply FullBounds.gap_tendsto_zero (Eventually.of_forall hb)
      (Eventually.of_forall fun i ↦ (bandPoint_pos (u.s i).witness.stable 1 false).le)
      u.tend_L_amplitude (mul_pos (u.extra_limit hc) u.scale_pos) hn
    intro t
    have he := u.tend_L t
    rwa [u.factor_L,eval_mul,eval_X] at he
  have he (i : ℕ) : (oddEnd (u.s i).source false).eval (z i) = 0 :=
    bandEnd_root (u.s i).witness.stable 1 false
  have hf := u.tend_end hz false
  simp only [he] at hf
  exact (u.odd_zero false).ne (tendsto_nhds_unique tendsto_const_nhds hf)

/-- All eight paths retain the true constant and the eighth coefficient. -/
theorem both_ends (hc : u.cuts ∈ saturated) : 0 < u.P.eval 0 ∧ 0 < u.top := by
  refine ⟨?_,u.top_of_saturated hc⟩
  by_cases he : u.cuts ∈ additional ∧ u.cuts.1 = 0
  · have h := u.dividedL_neg he.1 he.2
    refine u.even_constant.lt_of_ne fun hz ↦ ?_
    simp only [dividedL,eval_add,eval_mul,← hz,zero_mul,zero_add,u.lower_zero,add_zero] at h
    exact (mul_pos (mul_pos (mul_pos u.Q_zero (u.odd_zero _)) (u.odd_zero _))
      u.upper_zero).not_gt h
  · apply u.constant_pos
    unfold digit
    have hh : ∀ c ∈ saturated, ¬ (c ∈ additional ∧ c.1 = 0) →
        PhaseChart.positive.cell c.1 c.2 0 = 0 := by decide
    exact hh _ hc he

theorem recover (hc : u.cuts ∈ saturated) :
    ∃ φ : ℕ → ℕ, ∃ h : StrictMono φ, Nonempty (u.subrun h).Grid := by
  obtain ⟨_,ht⟩ := u.both_ends hc
  obtain ⟨φ,h,x,hx⟩ := u.select_finite ht
  exact ⟨φ,h,⟨⟨x,hx⟩⟩⟩

end
end SPR.N8.Shift.Run
