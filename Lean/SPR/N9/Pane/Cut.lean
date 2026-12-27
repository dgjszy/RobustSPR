import SPR.N9.Pane.Fits

/-!
# Each contraction is followed by a closed bisection
-/
namespace SPR.N9.Pane
noncomputable section

open SPR.N8.Dyadic SPR.N8.Scale44 Pole44
namespace Fits
variable {G : Geometry} {σ : ℝ} {r : Cell} (h : Fits G σ r)
include h

theorem halves : Fits G σ r.cut.1 ∨ Fits G σ r.cut.2 := by
  have small {a b : ℕ} (hab : a ≤ b) (hb : b ≤ unit) : (a+b)/2 ≤ unit := by omega
  unfold Cell.cut
  dsimp only
  split_ifs
  · rcases le_total G.i (val ((r.i+r.I)/2)) with e|e
    · exact Or.inl {h with I := ⟨G.ip.le,e⟩, limI := small (h.i.ok h.I) h.limI}
    · exact Or.inr {h with i := e}
  · rcases le_total G.b (val ((r.b+r.B)/2)) with e|e
    · exact Or.inl {h with B := ⟨G.bp.le,e⟩, limB := small (h.b.ok h.B) h.limB}
    · exact Or.inr {h with b := e}
  · rcases le_total G.J (val ((r.j+r.J)/2)) with e|e
    · exact Or.inl {h with J := ⟨G.Jpos.le,e⟩, limJ := small (h.j.ok h.J) h.limJ}
    · exact Or.inr {h with j := e}
  · rcases le_total G.δ (val ((r.d+r.D)/2)) with e|e
    · exact Or.inl {h with D := ⟨G.δp.le,e⟩, limD := small (h.d.ok h.D) h.limD}
    · exact Or.inr {h with d := e}
  · rcases le_total G.H (val ((r.h+r.H)/2)) with e|e
    · exact Or.inl {h with H := ⟨G.Hp.le,e⟩, limH := small (h.h.ok h.H) h.limH}
    · exact Or.inr {h with h := e}

end Fits
end
end SPR.N9.Pane
