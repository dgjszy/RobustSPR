import SPR.N8.Head11.Middle

/-!
# Pairing the central factors while retaining the last odd root
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Five View Chord Middle

namespace Bands

variable {K : Box 8} {W : Witness K} {o : Bool} {B : Data} {b : ℝ} (Z : Bands W o B b)

include Z

theorem back :
    let d := Chord.dist B.u B.v
    B.v / B.u * d B.d * d (W.band o 5 false) < d B.y ^ 2 * (B.L.val B.v / B.L.val B.u) := by
  let f := Chord.dist B.u B.v
  let g := W.band o
  have hc := Chord.left B.uv B.τc.le B.cu
  have hh := Chord.left B.uv (B.τa.trans (Z.a.trans (W.band_lt o
    (by decide : rootIndex 0 true < rootIndex 1 false)))).le (Z.b₁.trans Z.bu)
  have hj := Chord.right B.uv B.vx B.xj.le
  have hx := Chord.right B.uv B.vx Z.x.le
  have hp := mul_pos (sq_pos_of_pos (dist_pos B.τu B.uv))
    (sq_pos_of_pos (dist_small B.uv B.vx).1)
  apply lt_of_mul_lt_mul_left _ hp.le
  have h₀ := div_pos B.vpos B.upos
  calc
    _ = B.v/B.u*(f B.τ*f B.d*f B.x)*(f B.τ*f B.x*f (g 5 false)) := by dsimp only [f,g]; ring
    _ ≤ B.v/B.u*(f B.c*f B.d*f B.j)*(f (g 1 false)*f (g 3 false)*f (g 5 false)) := by
      unfold f g
      gcongr <;> first | assumption | unfold Chord.dist; positivity
    _ < _ := by
      have h := Z.middle
      dsimp only [f,g] at *
      linarith only [h]

end Bands

end
end SPR.N8.Head11
