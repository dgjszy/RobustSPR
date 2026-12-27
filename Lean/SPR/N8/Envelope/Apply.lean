import SPR.N8.Envelope.Shape
import SPR.N8.Envelope.Readings
import SPR.N8.Envelope.Sign
import SPR.N8.Intersection.Physical

/-!
# Apply the crossing inequality for every admissible slope
-/

namespace SPR.N8.Envelope

noncomputable section

open Reverse567 Axis Scene.Valid

/-- The free distance t is the one physical gap beyond the last upper root. -/
def tail (B : Frame) (w : ℝ) := (B.l - B.δ) / (B.x - w)

/-- Remaining scalar data after crossing. -/
def Scene.shape (S : Scene) (t y : ℝ) : Shape :=
  ⟨S.E, S.z, S.U, S.D + t, S.D, 1 / S.n, y, S.C⟩

variable {B : Frame} {w y : ℝ} (F : Reduced B w)

include F

theorem tailPos : 0 < tail B w :=
  div_pos (sub_pos.mpr (B.δq.trans B.ql)) (scale F.pivot)

theorem allPrices (hy : Offered (read B w) y) :
    Prices B w (1 / (read B w).V) 1 (1 / (read B w).n) (y / (B.x - w)) (read B w).C := by
  have P := F.pivot
  have h := valid P F.data F.coeff
  have ht := scale P
  have hv := h.vp
  have h₁ := F.crossing
  have ha := h.oneV
  have hb := (one_div_pos.mpr h.np).trans (lower P)
  have hi := (lower P).trans h₁.intercept
  have hc := (h.terminalCost.trans (terminal P)).trans h₁.cost
  have hk : 1 < 1 / (read B w).V := (one_lt_div hv).mpr ha
  refine ⟨one_div_pos.mpr hv, one_div_pos.mpr h.np, (div_lt_one h.np).mpr h.no,
    h.Cp, ?_, ?_, hi.trans (lt_mul_of_one_lt_left (hb.trans h₁.intercept) hk),
    hc.trans (lt_mul_of_one_lt_left (h.Cp.trans hc) hk), ?_⟩
  · rw [one_div, inv_mul_eq_div]
    exact (div_le_one hv).mpr (h₁.v.trans (ceiling P F.data F.coeff)).le
  · rw [one_div, inv_mul_eq_div]
    have he : (B.x - B.v) * (y / (B.x - w)) = (read B w).m * y := by
      dsimp only [read]
      ring
    rw [he]
    exact hy.2.trans (div_le_div_of_nonneg_right (xPrice P F.data F.coeff) hv.le)
  · have hx := h.sign hy (lt_add_of_pos_right _ (tailPos F))
    refine hx.trans_eq ?_
    dsimp only [read, tail]
    field_simp
    ring

theorem physical (hy : Offered (read B w) y) :
    ((read B w).shape (tail B w) y).Feasible := by
  apply Shape.unscale _ (scale F.pivot)
  have ht := scale F.pivot
  have he : (read B w).E * (B.x - w) = B.n - B.v := by
    dsimp only [Scene.E, read]
    field_simp
    ring
  have hl : ((read B w).D + tail B w) * (B.x - w) = B.l - B.n := by
    dsimp only [tail, read]
    field_simp
    ring
  have hu : (read B w).U * (B.x - w) = B.n := by rw [U F.pivot, div_mul_cancel₀ _ ht.ne']
  have hz : (read B w).z * (B.x - w) = B.n - B.x := div_mul_cancel₀ _ ht.ne'
  have hd : (read B w).D * (B.x - w) = B.δ - B.n := div_mul_cancel₀ _ ht.ne'
  dsimp only [Shape.stretch, Scene.shape]
  rw [he, hz, hu, hl, hd]
  exact (allPrices F hy).conclusion F

/-- No sign premise remains. The same positive distance must satisfy all
the tests obtained from the two physical masses. -/
theorem necessary :
    (read B w).Valid ∧ 0 < tail B w ∧
    ∀ y, Offered (read B w) y → ((read B w).shape (tail B w) y).Feasible :=
  ⟨valid F.pivot F.data F.coeff, tailPos F, fun _ hy => physical F hy⟩

theorem atUpper :
    ((read B w).shape (tail B w) (max (1 / (read B w).c) (read B w).X)).Feasible :=
  physical F (necessary F).1.best

end
end SPR.N8.Envelope
