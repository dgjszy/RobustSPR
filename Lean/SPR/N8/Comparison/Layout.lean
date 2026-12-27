import SPR.N8.Comparison.Model
import SPR.N8.Envelope.Apply
import SPR.N8.Envelope.Small

/-!
# The amplitudes on the seven charts
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

open Envelope.Scene.Valid

/-- Only the first three prices use 1-D as a denominator. -/
def Allowed (S : Scene) : Kind → Prop
  | .thin | .base | .improved => (S.n + 1) * S.D < 1
  | .direct | .far => True

def price (S : Scene) : Kind → ℝ
  | .thin => thin S
  | .base => 1 / S.c
  | .improved => strong S
  | .direct | .far => S.X

def weight (S : Scene) : Kind → ℝ
  | .thin | .base => S.m / (M S - S.m)
  | _ => S.m / (1 - S.m)

/-- The arguments of the polynomial template, in original coordinates. -/
def entry (S : Scene) (q : Kind) (t : ℝ) := data q S.z S.D t S.τ (weight S q)

namespace Layout

variable {S : Scene} (h : S.Valid) {q : Kind} (a : Allowed S q)

include h a

theorem wp : 0 < weight S q := by
  cases q with
  | thin | base => exact div_pos h.mp (sub_pos.mpr (h.boundM a))
  | _ => exact div_pos h.mp (sub_pos.mpr h.mt)

omit a in
private theorem small (hd : (S.n + 1) * S.D < 1) :
    let w := S.m / (M S - S.m)
    (S.z * (1 - S.D) + S.c * w) / ((1 - S.D) * (1 + w)) = S.E := by
  have hh := sub_pos.mpr (h.ds hd)
  have hp := sub_pos.mpr (h.boundM hd)
  have hw := div_pos h.mp hp
  have he : (1 - S.D) * M S = S.n * S.D := by
    unfold M
    field_simp
  dsimp only
  rw [div_eq_iff (by positivity)]
  field_simp
  have hf : S.c = S.z * (1 - S.D) + S.n * S.D := by unfold Scene.c Scene.n; ring
  rw [hf, ← he, Scene.E]
  ring

omit a in
private theorem large :
    let w := S.m / (1 - S.m)
    (S.z + w * S.n) / (1 + w) = S.E := by
  have hp := sub_pos.mpr h.mt
  have hw := div_pos h.mp hp
  dsimp only
  rw [div_eq_iff (by positivity)]
  field_simp
  unfold Scene.n Scene.E
  ring

theorem amplitude (t : ℝ) : (entry S q t).f / (entry S q t).s = S.E := by
  cases q with
  | thin | base => exact small h a
  | _ => exact large h

theorem valid {t : ℝ} (ht : 0 < t) : Valid (entry S q t) := by
  have hw := wp h a
  have hz := h.zp
  have hd := h.dp
  have hu := h.tp
  cases q
  all_goals
    try have hh := sub_pos.mpr (h.ds a)
    constructor <;> dsimp only [entry, data] <;> positivity

end Layout

end
end SPR.N8.Comparison
