import SPR.N8.Panels.Invert

/-!
# From the coefficient tests to the original coordinates
-/

namespace SPR.N8.Panels

noncomputable section

open Gram Lean.Grind.CommRing SPR.N6.Tail.ExprValue

namespace Panel

private theorem restoreE {z r d t u w : ℝ} (hz : 0 < z) (hl : z ≤ 1)
    (hu : 0 ≤ u) (hw : 0 ≤ w)
    (he : ∀ t u w : ℝ, 0 < value (vec r d t u w) E.coord.b ∧
      E.coord.pointAt (vec r d t u w) = vec z d t u w)
    (h : (E.table.eval (vec r d t u w)).Good) :
    (E.scaled.eval (vec r d t u w)).Good := by
  let x := vec r d t u w
  refine restore (j := value x (face E.scaled.J)) h ?_
  rw [face_eval, show corner x = vec r 0 0 u w from corner_vec _ _ _ _ _]
  have ha : value (vec r 0 0 u w) E.coord.a / value (vec r 0 0 u w) E.coord.b = z := by
    have hn := congrFun (he 0 u w).2 0
    rw [Change.pointAt, show E.coord.i = 0 from rfl, Function.update_self] at hn
    exact hn
  have hp : 0 < value (vec r 0 0 u w) E.coord.b := (he 0 u w).1
  refine positiveJ (c := E.coord) (r := E.depth.apply (raw E.kind)) hp ?_
  rw [setZ (c := E.coord) rfl z r 0 0 u w ha]
  have hb : 0 < value (vec z 0 0 u w) E.depth.b := by
    change 0 < ((2:ℕ):ℝ) + z
    positivity
  apply positiveJ hb
  have hx : value (vec z 0 0 u w) E.depth.a / value (vec z 0 0 u w) E.depth.b = 1 / (2 + z) := by
    change (((1:ℕ):ℝ) + (((2:ℕ):ℝ) + z) * 0) / (((2:ℕ):ℝ) + z) = _
    norm_num
  rw [setD (c := E.depth) rfl z _ 0 0 u w hx, actual]
  exact faceJ hz hl hu hw

/-- Undo the two positive common scales. In E the omitted expression is
first restored on the already cleared polynomial. -/
theorem InChart.good {p : Panel} {z D t u w : ℝ} (h : p.InChart z D) (v : p.Verified)
    (hz : 0 < z) (he : p = E → z ≤ 1) (ht : 0 ≤ t) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    (formula p.kind z D t u w).Good := by
  obtain ⟨r, d, hr, hd, hc⟩ := h
  have hs := v.good _ (nonneg hr hd ht hu hw)
  have hk : (p.scaled.eval (vec r d t u w)).Good := by
    by_cases hp : p = E
    · subst p
      exact restoreE hz (he rfl) hu hw (fun t u w => ⟨(hc t u w).1, (hc t u w).2.1⟩) hs
    · simpa only [table, if_neg hp] using hs
  obtain ⟨hb, ha, hd, hf⟩ := hc t u w
  have h₁ := p.coord.spec hb _ hk
  rw [ha] at h₁
  have h₂ := p.depth.spec hd _ h₁
  rw [hf, actual] at h₂
  exact h₂

end Panel

end
end SPR.N8.Panels
