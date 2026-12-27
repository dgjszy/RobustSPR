import SPR.N9.Splice.Mix

/-!
# Strict interior pricing at upper rows of the limiting box
-/
namespace SPR.N9.Splice
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology

variable {K J : Box 9} {b f : ℝ[X]} {u : Run K b} {v : Run J f}

/-- The lower even and both odd polynomials agree in the two limits. -/
structure Shared (u : Run K b) (v : Run J f) : Prop where
  low : u.A false false = v.A false false
  odd : ∀ m, u.A true m = v.A true m

theorem Shared.symm (h : Shared u v) : Shared v u :=
  ⟨h.low.symm,fun m ↦ (h.odd m).symm⟩

/-- Strict interior prices use the full weakness at both corners. If the new
even block vanishes, the contact on either sheet contradicts simplicity. -/
theorem interior (h : Shared u v) {i : Fin 10} (hi : u.ec i = true)
    (hlt : (u.A false true).eval (u.t i) < (v.A false true).eval (u.t i)) :
    0 < u.read (v.P false) (v.P true) i := by
  have ht : 0 < u.t i := lt_of_le_of_ne (u.nonneg i) (by
    intro hz
    have hh := (u.at_zero i hz.symm).2
    rw [Run.ec,hh] at hi
    exact Bool.false_ne_true hi)
  have h₁ := u.margin false ht.le
  rw [h.low] at h₁
  have hn (e : Bool) := v.nonneg_S e (u.oc i) (u.t i) ht.le
  have hz := hn false
  have hv := hn true
  rw [Run.read,Run.entryF,Run.entryH,hi,if_pos rfl,if_pos rfl,Run.H₀,h.odd]
  simp only [Run.S,Run.spectrum,eval_add,eval_mul,eval_X] at hz hv
  change 0 ≤ (v.P false).eval _ * _ + _ * (v.P true).eval _ * _ at hz hv
  rcases lt_trichotomy 0 ((v.P false).eval (u.t i)) with hp|hp|hp
  · linarith only [hz,mul_lt_mul_of_pos_right h₁ hp]
  · have hs : 0 < (v.S false (u.oc i)).eval (u.t i) := lt_of_le_of_ne (hn false)
      (fun he ↦ (v.axis_ne ht he.symm).1 hp.symm)
    rw [Run.S,Run.spectrum,eval_add,eval_mul,eval_mul,eval_mul,eval_X] at hs
    change 0 < (v.P false).eval _ * _ + _ * (v.P true).eval _ * _ at hs
    rw [← hp] at hs ⊢
    linarith only [hs]
  linarith only [hv,mul_lt_mul_of_neg_right hlt hp]

end
end SPR.N9.Splice
