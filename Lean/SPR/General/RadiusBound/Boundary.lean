import SPR.General.RadiusBound.NominalAxes

/-!
# Passing inequalities to axis roots and to the radius boundary

Continuity at every positive squared frequency removes the finite set
of exceptional evaluation points. The supremum removes the strict
inequality on the auxiliary stable radius.
-/
namespace SPR.General.RadiusBound

open Filter Set Polynomial
open scoped Topology
noncomputable section

/-- A continuous inequality checked off finitely many positive points holds at all of them. -/
theorem le_at_positive_of_off_finite {S : Set ℝ} (hS : S.Finite)
    {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ y : ℝ, 0 < y → y ∉ S → f y ≤ g y) : f x ≤ g x := by
  by_contra! hn
  have hfilt : ∀ᶠ y in 𝓝 x, g y < f y := hg.eventually_lt hf hn
  have hpos : ∀ᶠ y in 𝓝 x, 0 < y := isOpen_Ioi.mem_nhds hx
  have hd : Dense (univ \ S) := dense_univ.diff_finite hS
  obtain ⟨y,hy,hy'⟩ := hd.inter_nhds_nonempty (hfilt.and hpos)
  exact (not_lt_of_ge (h y hy'.2 hy.2)) hy'.1

/-- Bounds linear in the radius pass from strictly stable radii to their supremum. -/
theorem mul_hurwitzRadius_le {n : ℕ} {c : ℝ[X]} {h : Direction n}
    (hc : c.Monic) (hd : c.natDegree = n) (hs : IsHurwitz c) {u v : ℝ}
    (hu : 0 ≤ u) (hbudget : ∀ r : ℝ, 0 ≤ r → r < hurwitzRadius c h → r*u ≤ v) :
    hurwitzRadius c h*u ≤ v := by
  rcases hu.eq_or_lt with hu | hu
  · rw [← hu,mul_zero]
    simpa using hbudget 0 le_rfl (hurwitzRadius_pos h hc hd hs)
  · apply (le_div_iff₀ hu).mp
    apply csSup_le ⟨0, zero_mem_stableRadii hc hd hs⟩
    intro r hr
    obtain ⟨hr₀,hrR⟩ := (mem_stableRadii_iff hc hd hs).mp hr
    exact (le_div_iff₀ hu).mpr (hbudget r hr₀ hrR)

end
end SPR.General.RadiusBound
