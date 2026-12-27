import SPR.N9.Across45.Read
import SPR.N9.Limit.Close

/-!
# The last regular reciprocal pair has eight raw rows in the reciprocal orientation
-/
namespace SPR.N9.TwinSlide
noncomputable section

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound Bands Transport Limit
open Set Filter
open scoped Topology
open Normal Across45
variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

def word : Pattern := ⟨.positive,1,4,9⟩

theorem digits : (List.range 10).map word.cell = [0,2,2,3,4,5,5,6,6,8] := by decide

/-- Row numbers here are physical. In particular the first row, which
could tend to zero, never appears in a reciprocal. -/
def frame (R : Realization K b d) (he : d = word) : Layout where
  D := (raw R).flip
  ok := (raw_valid R (by rw [he]; rfl) (by rw [he]; rfl)).flip
  low := Pin.reverse (raw_valid R (by rw [he]; rfl) (by rw [he]; rfl))
    (by decide) (by decide) (rawPin (by rw [he]; rfl)
      ⟨8,by rw [he]; rfl,by rw [he]; rfl,by rw [he]; rfl⟩)
  high := Pin.reverse (raw_valid R (by rw [he]; rfl) (by rw [he]; rfl))
    (by decide) (by decide) (rawPin (by rw [he]; rfl)
      ⟨7,by rw [he]; rfl,by rw [he]; rfl,by rw [he]; rfl⟩)
  early := Pin.reverse (raw_valid R (by rw [he]; rfl) (by rw [he]; rfl))
    (by decide) (by decide) (rawPin (by rw [he]; rfl)
      ⟨6,by rw [he]; rfl,by rw [he]; rfl,by rw [he]; rfl⟩)
  early₂ := Pin.reverse (raw_valid R (by rw [he]; rfl) (by rw [he]; rfl))
    (by decide) (by decide) (rawPin (by rw [he]; rfl)
      ⟨5,by rw [he]; rfl,by rw [he]; rfl,by rw [he]; rfl⟩)
  mid := Pin.reverse (raw_valid R (by rw [he]; rfl) (by rw [he]; rfl))
    (by decide) (by decide) (rawPin (by rw [he]; rfl)
      ⟨4,by rw [he]; rfl,by rw [he]; rfl,by rw [he]; rfl⟩)
  mid₂ := Pin.reverse (raw_valid R (by rw [he]; rfl) (by rw [he]; rfl))
    (by decide) (by decide) (rawPin (by rw [he]; rfl)
      ⟨3,by rw [he]; rfl,by rw [he]; rfl,by rw [he]; rfl⟩)
  late := Pin.reverse (raw_valid R (by rw [he]; rfl) (by rw [he]; rfl))
    (by decide) (by decide) (rawPin (by rw [he]; rfl)
      ⟨2,by rw [he]; rfl,by rw [he]; rfl,by rw [he]; rfl⟩)
  late₂ := Pin.reverse (raw_valid R (by rw [he]; rfl) (by rw [he]; rfl))
    (by decide) (by decide) (rawPin (by rw [he]; rfl)
      ⟨1,by rw [he]; rfl,by rw [he]; rfl,by rw [he]; rfl⟩)

end
end SPR.N9.TwinSlide
