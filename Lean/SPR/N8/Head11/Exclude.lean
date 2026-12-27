import SPR.N8.Head11.Front
import SPR.N8.Head11.Back
import SPR.N8.Head11.Transfer
import SPR.N8.Head11.Short
import SPR.N8.Head11.Conflict
import SPR.N8.Slope.Negative

/-!
# The two lower-odd contacts exclude the negative pair
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Five View Chord Middle

namespace Bands

variable {K : Box 8} {W : Witness K} {o : Bool} {B : Data} {b : ℝ} (Z : Bands W o B b)

include Z

/-- The last true odd root is the same on both chords. -/
theorem impossible (he : First W o B b) (hl : TailPeak.Late B) : False := by
  obtain ⟨I⟩ := B.interp
  obtain ⟨P⟩ := I.projection
  obtain ⟨R⟩ := P.coords
  let F : Slope.Axis B := ⟨I,P,R⟩
  obtain ⟨hq,hm⟩ := F.negative hl
  obtain ⟨hp,hf⟩ := read B.τp B.τa Z.ab Z.bc (B.cx.trans B.xy) Z.g hm (Z.front he)
  have ht := transfer B.apos Z.ab Z.bu B.uv B.vy Z.g hm hq B.L.pp hf
  obtain ⟨hd,hh⟩ := short B.upos B.uv B.vd B.vy Z.g hm ht Z.back
  exact conflict F hp hm hd hh

end Bands

end
end SPR.N8.Head11
