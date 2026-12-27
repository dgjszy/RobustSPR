import SPR.General.QuarticLift.Parameters

/-!
# Strictly improving the lower slope on an outer box with the same support
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)}

theorem rate_identity (J : RawBox (m + 1)) :
    rate J * (lower J * upper J) = prev J * (lower J + upper J) := by
  rw [rate, ← scale_eq J]
  ring

/-- Enlarge the upper leading endpoint first. All other movements
may then be sufficiently small. No frozen position is opened. -/
theorem wider (hs : J.Stable) (hl : lower J < upper J) :
    ∃ B : RawBox (m + 1), B.Stable ∧ J.Inside B ∧
      (∀ i, B.lower i < B.upper i ↔ J.lower i < J.upper i) ∧
      lower B < upper B ∧ rate B < rate J := by
  obtain ⟨D, hD, hi, ht⟩ := RawBox.sparse_outer hs
  let l (e : ℝ) (i) := max (D.lower i) (J.lower i - e)
  let u (e : ℝ) (i) := if i = Fin.last (m + 1) then D.upper i else min (D.upper i) (J.upper i + e)
  let a (e : ℝ) := top (rest (u e))
  let t (e : ℝ) := top (l e)
  have ha : Continuous a := by
    have he : ∀ e, a e = min (prev D) (prev J + e) := by
      intro e
      simp [a, top, rest, u, prev, Fin.castSucc_ne_last]
    rw [funext he]
    fun_prop
  have hlt : Continuous t := by unfold t top l; fun_prop
  have ho : IsOpen {e | a e * (t e + upper D) < rate J * (t e * upper D)} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have ht₀ : t 0 = lower J := by simp [t, l, top, lower, max_eq_right (hi.bounds _).1]
  have ha₀ : a 0 = prev J := by
    simp [a, top, rest, u, prev, Fin.castSucc_ne_last, min_eq_right (hi.bounds _).2]
  have hb : upper J < upper D := (hi.room _ hl).2
  have hh : (0 : ℝ) ∈ {e | a e * (t e + upper D) < rate J * (t e * upper D)} := by
    simp only [Set.mem_setOf_eq, ha₀, ht₀, rate, ← scale_eq J]
    linarith only [mul_pos (mul_pos (scale_pos J) (sq_pos_of_pos (lower_pos J)))
      (sub_pos.mpr hb)]
  have hevent : ∀ᶠ e : ℝ in 𝓝[>] 0, a e * (t e + upper D) <
      rate J * (t e * upper D) := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hh)
  obtain ⟨e, he, he'⟩ := (hevent.and
    (self_mem_nhdsWithin : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e)).exists
  have hlo (i) : l e i ≤ J.lower i := max_le (hi.bounds i).1 (sub_le_self _ he'.le)
  have hup (i) : J.upper i ≤ u e i := by
    unfold u
    split
    · exact (hi.bounds i).2
    exact le_min (hi.bounds i).2 (le_add_of_nonneg_right he'.le)
  have hub (i) : u e i ≤ D.upper i := by
    unfold u
    split
    · exact le_rfl
    exact min_le_left ..
  let B : RawBox (m + 1) := {
    lower := l e
    upper := u e
    positive := fun i ↦ (D.positive i).trans_le (le_max_left ..)
    ordered := fun i ↦ (hlo i).trans ((J.ordered i).trans (hup i)) }
  have hU : upper B = upper D := by simp [upper, top, B, u]
  have hr : J.Inside B := by
    refine ⟨fun i ↦ ⟨hlo i, hup i⟩, fun i h ↦ ?_⟩
    refine ⟨max_lt (hi.room i h).1 (sub_lt_self _ he'), ?_⟩
    change J.upper i < u e i
    unfold u
    split
    · exact (hi.room i h).2
    exact lt_min (hi.room i h).2 (lt_add_of_pos_right _ he')
  refine ⟨B, ?_, hr, ?_, (hlo _).trans_lt (hl.trans_le (hup _)), ?_⟩
  · intro p hp
    apply hD p
    exact ⟨hp.1, fun i ↦ ⟨(le_max_left ..).trans (hp.2 i).1, (hp.2 i).2.trans (hub i)⟩⟩
  · intro i
    exact ⟨fun h ↦ (ht i).mp ((le_max_left ..).trans_lt (h.trans_le (hub i))),
      fun h ↦ (hlo i).trans_lt (h.trans_le (hup i))⟩
  apply lt_of_mul_lt_mul_right _ (mul_pos (lower_pos B) (upper_pos B)).le
  rw [rate_identity, hU]
  exact he

end
end SPR.General.QuarticLift
