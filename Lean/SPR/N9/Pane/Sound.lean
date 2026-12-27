import SPR.N9.Pane.Keep
import SPR.N9.Pane.Cut
import SPR.N9.Pane.Region

/-!
# One invariant for every internal node and every checked subtree
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Scale44 Pole44

namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem survives (n : ℕ) : Cell.scan n r = false := by
  induction n generalizing r with
  | zero => exact h.live
  | succ n ih =>
    obtain ⟨p,he,hp⟩ := h.branch
    simp only [Cell.scan,he]
    rcases hp.halves with hl | hr
    · simp only [ih hl,Bool.false_and]
    · simp only [ih hr,Bool.and_false]

end Fits

namespace Cell

theorem Closed.excludes {G : Geometry} {σ : ℝ} {c : Option Cell} (tree : Closed c) :
    ∀ r, c = some r → Fits G σ r → False := by
  induction tree with
  | checked ok =>
    intro r hc h
    rw [hc,verified,h.survives] at ok
    contradiction
  | both _ _ left right =>
    intro r hc h
    obtain ⟨p,he,hp⟩ := h.branch
    rcases hp.halves with hl | hr
    · exact left _ (by rw [hc]; simp only [turn,he,Bool.false_eq_true,if_false]) hl
    · exact right _ (by rw [hc]; simp only [turn,he,if_true]) hr

end Cell

theorem refute (done : Cell.Closed (some Cell.initial)) {G : Geometry} {σ : ℝ}
    (A : Tests G σ) : False :=
  done.excludes _ rfl (Fits.initial A)

end
end SPR.N9.Pane
