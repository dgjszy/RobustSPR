import SPR.N8.Faces.Outer
import SPR.N8.Origin.Synthesis

/-!
# Strict synthesis on every proper subbox of a weakly feasible octic box

The original weak test may have either missing end. Any nonempty
proper coefficient subbox is covered, including one obtained by
changing a single endpoint or fixing a formerly varying coefficient.
-/

namespace SPR.N8

open Polynomial SPR.General

noncomputable section

variable {K J : Box 8}

private theorem outer_weak (hs : K.Stable) {b : ℝ[X]} (hd : b.natDegree ≤ 8)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w)
    {c : RowSpace 8} {r : ℝ} (hr : 0 < r) (hc : ∀ j : Fin 9, c j = r * b.coeff j) :
    ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a (numeratorPoly c) w := by
  intro a ha w
  have hp : 0 < 1+w^2 := by positivity
  have hu : w^2/(1+w^2) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).2 (by linarith)⟩
  have hm := K.compactRow_mem ha hu
  have h : 0 ≤ rowDot (compactRow a (w^2/(1+w^2))) c := by
    have hv := mul_nonneg hr.le (weak_rows hs hd hw _ hm)
    simpa only [rowDot,hc,Finset.mul_sum,mul_left_comm] using hv
  rw [rowDot_at_frequency ha.2.1.le] at h
  have hh : 0 ≤ Segment.pairing a (numeratorPoly c) w := by
    simpa using (le_div_iff₀ (pow_pos hp 8)).mp h
  change 0 ≤ (Segment.value (numeratorPoly c) (Complex.I * w) /
    Segment.value a (Complex.I * w)).re
  rw [Segment.real_ratio]
  exact div_nonneg hh (Complex.normSq_nonneg _)

/-- A strict inward change of even one endpoint is sufficient. The
weak hypothesis refers to the entire original outer box. -/
theorem hasSPR_of_proper_subbox (hs : K.Stable) {b : ℝ[X]} (hn : b ≠ 0)
    (hd : b.natDegree ≤ 8) (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w)
    (hl : K.lower ≤ J.lower) (hu : J.upper ≤ K.upper) (hne : J ≠ K) :
    J.HasSPR := by
  have hsub (a) (ha : J.Contains a) : K.Contains a :=
    ⟨ha.1,ha.2.1,fun j ↦ ⟨(hl j).trans (ha.2.2 j).1,(ha.2.2 j).2.trans (hu j)⟩⟩
  have hj : J.Stable := fun a ha ↦ hs a (hsub a ha)
  by_contra hf
  obtain ⟨W,t,ht,he⟩ := witness_of_weak hj hf hn hd (fun a ha ↦ hw a (hsub a ha))
  exact hne (W.outer_eq hs hsub (outer_weak hs hd hw ht he) hl hu)

end
end SPR.N8
