import SPR.N8.Bounds445.SampleBounds

/-!
# Simultaneous transfer at all five sampling points
-/

namespace SPR.N8.Bounds445

noncomputable section

open Dyadic

open Scale44 Shared44 Projection445

namespace Fits

variable {P : Profile} {b : Cell} (h : Fits P b)

private theorem all {R : ℕ → Prop} {op : ℕ → ℕ → ℕ} (f : ℕ → ℕ) {u : ℕ} (hu : R u)
    (hr : ∀ {a b : ℕ}, R a → R b → R (op a b))
    (hf : ∀ {p : ℕ}, 0 < val p → val p < 1 → R (f p)) :
    R (Cell.atPoints f op u) := by
  refine hr (hr (hr (hf ?_ ?_) (hf ?_ ?_)) (hr (hf ?_ ?_) (hf ?_ ?_)))
    (hr (hf ?_ ?_) hu)
  all_goals norm_num [val,unit]

include h

theorem Ktop (V : Conditions P) : Hi (Cell.atPoints b.kUpper min b.K) P.G.k := by
  apply all (R := fun i => Hi i P.G.k) b.kUpper h.K Hi.best
  intro p h₁ h₂
  let S : Window445.Sample P := ⟨val p,h₁,h₂⟩
  exact h.kUpper (S := S) rfl V

theorem Xtop (V : Conditions P) : Hi (Cell.atPoints b.xUpper min b.X) P.xp := by
  apply all (R := fun i => Hi i P.xp) b.xUpper h.X Hi.best
  intro p h₁ h₂
  let S : Window445.Sample P := ⟨val p,h₁,h₂⟩
  exact h.xUpper (S := S) rfl V

theorem lLow (V : Conditions P) : Lo (Cell.atPoints b.lLower max b.l) P.lam₀ := by
  apply all (R := fun i => Lo i P.lam₀) b.lLower h.l Lo.best
  intro p h₁ h₂
  let S : Window445.Sample P := ⟨val p,h₁,h₂⟩
  exact h.lLower (S := S) rfl V

private theorem rebuildWindows {k x l : ℕ} (hk : Hi k P.G.k) (hx : Hi x P.xp)
    (hl : Lo l P.lam₀) : Fits P { b with K := k, X := x, l := l } :=
  { h with K := hk, X := hx, l := hl }

theorem windows (V : Conditions P) : Fits P b.windows :=
  h.rebuildWindows (h.Ktop V) (h.Xtop V) (h.lLow V)

end Fits

end
end SPR.N8.Bounds445
