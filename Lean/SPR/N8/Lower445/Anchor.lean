import SPR.N8.Recovery.Retention

/-!
# Moving the first negative sample along the degree-twelve comparison
-/

namespace SPR.N8.Lower445

noncomputable section

open General General.RadiusBound


open Polynomial Filter FullPaths
open scoped Topology

/-- Changing just one sample of a saturated comparison leaves the
negative-axis estimate available at its new position. -/
theorem move {P : ℝ[X]} {x : Fin 13 → ℝ} {z M : ℝ} (h : Saturates P 12 M x)
    (a : x 0 < z) (b : z < x 2) (hz : P.eval z < 0) : FullBounds P 11 M z := by
  let y := fun i => if i = (1 : Fin 13) then z else x i
  have hy : Saturates P 12 M y := by
    refine ⟨h.degree, Fin.strictMono_iff_lt_succ.mpr ?_, h.nonneg, h.bounded, ?_⟩
    · intro i
      by_cases h₀ : i = 0
      · subst i
        exact a
      by_cases h₁ : i = 1
      · subst i
        exact b
      have e : i.castSucc ≠ 1 := fun h => h₁ (Fin.ext (congrArg (@Fin.val 13) h))
      have f : i.succ ≠ 1 := fun h => h₀ (Fin.succ_injective _ h)
      simp only [y, if_neg e, if_neg f]
      exact h.ordered Fin.castSucc_lt_succ
    · intro i
      by_cases he : i = 1
      · subst i
        exact hz
      simp only [y, if_neg he]
      exact h.signs i
  exact hy.fullBounds

variable {K : Box 8} (u : Shift.Run K)

/-- A negative reading anywhere before row one gives a valid first gap. -/
theorem gap (hc : u.cuts = (4, 8)) (i : ℕ) {z : ℝ} (a : 0 < z)
    (b : z < u.point i 1) (hz : (u.test (.even false) i).eval z < 0) :
    FullBounds (u.test (.even false) i) 11 (u.s i).lastRoot z := by
  have hh : Checks u.cuts.1 u.cuts.2 (.even false) 12 (initialPath true) := by
    rw [hc]
    decide +kernel
  obtain ⟨R, hR⟩ := (u.live i).saturates (u.s i).witness.stable (u.s i).witness.failed
    (u.s i).witness.cert hh
  exact move hR a b hz

/-- A weak even zero between the first two contacts can be chosen well
away from zero relative to the first contact, with nonnegative comparison. -/
theorem choose_root (hc : u.cuts = (4, 8)) (z : ℕ → ℝ)
    (hp : ∀ i, 0 < z i) (hb : ∀ i, z i < u.point i 1)
    (he : ∀ i, (evenAxis (u.s i).weak).eval (z i) = 0)
    (c : ℝ) (h : 0 < c) :
    ∃ i, c * (u.s i).node < z i ∧ 0 ≤ (u.test (.even false) i).eval (z i) := by
  by_contra! hn
  let y (i : ℕ) := if c * (u.s i).node < z i then z i else (u.s i).node
  have hy (i : ℕ) : FullBounds (u.test (.even false) i) 11 (u.s i).lastRoot (y i) := by
    unfold y
    split
    · rename_i ht
      exact gap u hc i (hp i) (hb i) (hn i ht)
    · exact (u.live i).initial_bounds (u.s i).witness.stable (u.s i).witness.failed
        (u.s i).witness.cert (by rw [hc]; decide)
  have h₀ (i : ℕ) : 0 ≤ y i := by
    unfold y
    split
    · exact (hp i).le
    · exact (u.point_pos i 0).le
  have ht := (u.initial_limit (by rw [hc]; decide)).2
  have ht' := (u.T_bound hy h₀).2
  have hz : Tendsto z atTop (𝓝 0) := by
    have hr := ((tendsto_const_nhds (x := c)).mul ht).add ht'
    rw [mul_zero, zero_add] at hr
    refine squeeze_zero (fun i => (hp i).le) (fun i => ?_) hr
    dsimp only
    unfold y
    split
    · exact le_add_of_nonneg_left (mul_pos h (u.point_pos i 0)).le
    · rename_i hne
      exact (le_of_not_gt hne).trans (le_add_of_nonneg_right (u.point_pos i 0).le)
  have ha := u.tend_even hz
  simp only [he] at ha
  exact (u.both_ends (by rw [hc]; decide)).1.ne
    (tendsto_nhds_unique tendsto_const_nhds ha)

end
end SPR.N8.Lower445
