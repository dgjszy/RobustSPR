import SPR.N8.Comparison.Layout

/-!
# Recovering both prices from the integer templates
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

open Envelope.Scene.Valid

namespace Layout

variable {S : Scene} (h : S.Valid) {q : Kind} (a : Allowed S q)

include h a

def B (S : Scene) :=
  S.n * S.δ * (1 + 3 * S.τ) + 3 * S.τ ^ 2 * (S.δ + S.z)

def p (S : Scene) := S.n ^ 2 + S.n + 1

omit a in
theorem bp : 0 < B S := by
  have hn := h.np
  have hd := h.δp
  have hz := h.zp
  have ht := h.tp
  unfold B
  positivity

omit a in
private theorem cost :
    S.D * (p S * (1 + 3 * S.τ + 3 * S.τ ^ 2)) / (S.z * (S.n + 2) * B S) = S.C := by
  have hn := h.np
  have hd := h.δp
  have hz := h.zp
  have ht := h.tp
  have hb := bp h
  have hk := h.Kp
  have he : (S.δ * S.n + (S.δ + S.z) * S.K) * (3 * S.τ + 1) = B S := by
    unfold Scene.K B
    field_simp
    ring
  have hv : (1 + S.K) * (3 * S.τ + 1) = 1 + 3 * S.τ + 3 * S.τ ^ 2 := by
    unfold Scene.K
    field_simp
    ring
  rw [← hv, ← he, Scene.C, Scene.b₁, p]
  field_simp

omit a in
theorem rate (q : Kind) (t : ℝ) :
    (entry S q t).D * (entry S q t).k / (entry S q t).y = S.C := by
  cases q <;> exact cost h

omit a in
private theorem better (hd : (S.n + 1) * S.D < 1) :
    S.n * (S.n + 2) * B S * S.c * (1 - S.D) /
      (S.n * (S.z * (S.n + 2) * B S) * (1 - S.D + S.c * S.D)) = strong S := by
  have hn := h.np
  have hz := h.zp
  have hb := bp h
  have hc := h.cp
  have hh := sub_pos.mpr (h.ds hd)
  have hp := h.dp
  have he : S.z + M S = S.c / (1 - S.D) := by
    unfold M
    field_simp
    unfold Scene.c Scene.n
    ring
  rw [strong, he]
  field_simp

theorem firstPrice (t : ℝ) (hq : q ≠ .base) :
    (entry S q t).X / (entry S q t).M = price S q := by
  have hn := h.np
  have hz := h.zp
  have hb := bp h
  have hp := h.dp
  have hd := h.δp
  cases q with
  | thin =>
    change S.n * (S.n + 2) * B S * S.c /
      (S.n * (S.z * (S.n + 2) * B S) * (4 * S.D)) = thin S
    unfold thin
    field_simp
  | base => exact False.elim (hq rfl)
  | improved => exact better h a
  | direct | far =>
    change S.n * (S.n + 2) * B S * S.c * p S /
      (S.n * (S.z * (S.n + 2) * B S) * ((2 * S.n + 1) * S.δ)) = S.X
    unfold Scene.X Scene.b₀ p
    field_simp

end Layout

end
end SPR.N8.Comparison
