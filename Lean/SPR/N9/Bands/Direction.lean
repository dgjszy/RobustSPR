import SPR.N9.Bands.Mark
import SPR.N9.Bands.ContactSigns

/-!
# The two directions at one crossed level

The front hit lies strictly after the early root. The back hit lies
strictly before the late root. When both are present, the two hits
are ordered by the two different reference cells. The comparison
readings below refer to those very same positions.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss Bands

/-- A live slot facing one specified direction of one true band. -/
structure Hit (d : Pattern) (odd : Bool) (k : Fin 4) (front : Bool) (i : Fin 10) : Prop where
  live : d.chart.live i
  dir : d.chart.up i = front
  cell : d.cell i = target odd k front

namespace Hit

variable {K : Box 9} {b : ℝ[X]} {d : Pattern} {odd front : Bool}
  {k : Fin 4} {i j : Fin 10}

theorem obtain_hit (h : d.hit odd k front) : ∃ i, Hit d odd k front i := by
  obtain ⟨i,hl,hu,hc⟩ := d.of_hit h
  exact ⟨i,hl,hu,hc⟩

theorem source (h : Hit d odd k front i) : d.source i = target odd k (!front) := by
  rw [Pattern.source,h.cell,h.dir]
  cases front <;> simp [target,level]
  omega

theorem choices (h : Hit d odd k front i) :
    choice odd (d.cell i) = moving k front ∧ choice (!odd) (d.cell i) = fixed odd k := by
  rw [h.cell]
  exact target_choice _ _ _

theorem first (h : Hit d odd k true i) (R : Realization K b d) :
    root R.ref.stable odd (early k) k < R.t i := by
  have hh := R.after h.live odd k (by rw [h.source]; simp [target])
  rwa [h.choices.1,show moving k true = early k from rfl] at hh

theorem last (h : Hit d odd k false i) (R : Realization K b d) :
    R.t i < root R.ref.stable odd (!early k) k := by
  have hh := R.before h.live odd k (by rw [h.source]; simp [target,level])
  rwa [h.choices.1,show moving k false = (!early k) from rfl] at hh

theorem order (h : Hit d odd k true i) (g : Hit d odd k false j)
    (R : Realization K b d) : R.t i < R.t j := by
  apply R.order h.live g.live
  by_contra! hle
  have hm := (R.mode.ordered R.ref R.phase).mono hle
  rw [R.slots,R.slots,h.cell,g.cell] at hm
  simp [target,level] at hm

theorem side_read (h : Hit d odd k front i) (R : Realization K b d) :
    Signed (moving k front) ((side K b odd (fixed odd k)).eval (R.t i)) := by
  have hh := R.side_sign h.live odd
  rwa [h.choices.1,h.choices.2] at hh

theorem joint_read (h : Hit d odd k front i) (R : Realization K b d) :
    Signed (odd == front) ((joint K b).eval (R.t i)) := by
  have hh := R.joint_sign h.live
  rwa [h.cell,target_sym] at hh

theorem gap_read (h : Hit d (!odd) k front i) (R : Realization K b d) :
    Signed (fixed (!odd) k) ((side K b odd (moving k front)).eval (R.t i)) := by
  have hh := R.side_sign h.live odd
  have hc := h.choices.2
  rw [Bool.not_not] at hc
  rwa [hc,h.choices.1] at hh

end Hit
end SPR.N9

