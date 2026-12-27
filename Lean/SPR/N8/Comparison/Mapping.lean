import SPR.N8.Comparison.Coefficients
import SPR.N8.Comparison.Ordinary
import SPR.N8.Comparison.BaseScale
import SPR.N8.Panels.Back

/-!
# Transferring the exact physical model to each verified chart
-/

namespace SPR.N8.Comparison

noncomputable section

open Gram Panels Envelope

open Envelope.Scene.Valid

namespace Layout

variable {S : Scene} (h : S.Valid) {q : Kind} (a : Allowed S q)

include h a

theorem identify (t x : ℝ) :
    model (entry S q t) x = S.shape t x := by
  unfold model
  rw [amplitude h a, rate h]
  cases q <;> rfl

def chosen (d : Data ℝ) (q : Kind) := if q = .base then basic d else normal d

theorem same (t : ℝ) : chosen (entry S q t) q = S.shape t (price S q) := by
  rw [chosen]
  split
  · rename_i he
    subst q
    exact identify h a t _
  · rename_i he
    rw [normal, firstPrice h a t he, identify h a]

omit h a in
theorem impossible (q : Kind) (z D t u w : ℝ)
    (hd : Valid (data q z D t u w)) (v : (chosen (data q z D t u w) q).Feasible)
    (hr : (formula q z D t u w).Good) : False := by
  cases q with
  | thin | improved | direct => exact hd.usual v hr
  | base => exact BaseRow.excludes hd v hr
  | far => exact hd.far v hr

omit a in
/-- One chart suffices. A single distance t and all the prices here come
from the same pair of physical masses. -/
theorem exclude {t : ℝ} (ht : 0 < t) (p : Panel) (v : p.Verified)
    (hc : p.InChart S.z S.D) (he : p = Panel.E → S.z ≤ 1)
    (ha : Allowed S p.kind) (hf : (S.shape t (price S p.kind)).Feasible) : False := by
  rw [← same h ha] at hf
  exact impossible _ _ _ _ _ _ (valid h ha ht) hf
    (hc.good v h.zp he ht.le h.tp.le (wp h ha).le)

end Layout

end
end SPR.N8.Comparison
