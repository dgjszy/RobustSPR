import SPR.N8.Head11.Ratios

/-!
# Pairing all true and weak factors on the early chord
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Five View Chord Middle

namespace Bands

variable {K : Box 8} {W : Witness K} {o : Bool} {B : Data} {b : ℝ} (Z : Bands W o B b)

include Z

theorem pair :
    let d := Chord.dist B.a b
    d B.c * d B.d * d B.j * ratio B.a b (H K o false) * ratio B.a b (E K o false) ≤
      d B.τ * d B.x ^ 2 * d B.y * d (W.band o 5 false) * ratio B.a b (E K o true) := by
  let f := Chord.dist B.a b
  let g := W.band o
  have h₁ := Chord.right Z.ab Z.bc Z.c
  have h₂ := Chord.right Z.ab (Z.bc.trans B.cd) B.dx.le
  have h₃ := Chord.right Z.ab (Z.bc.trans (B.cd.trans B.dj)) Z.j
  have h₄ := Chord.inside Z.a
    (W.band_lt o (by decide : rootIndex 0 true < rootIndex 1 false)).le Z.b₁
  have hb : b < W.band o 3 false := (Z.bc.trans B.cx).trans Z.x
  have h₅ := Chord.right Z.ab hb
    (W.band_lt o (by decide : rootIndex 3 false < rootIndex 4 true)).le
  have h₆ := Chord.left Z.ab Z.τ.le B.τa
  have hi : b < W.band o 2 false := Z.bc.trans_le
    (Z.c.trans (W.band_lt o (by decide)).le)
  have h₇ := Chord.right Z.ab hi (Z.n.trans B.dx.le)
  have h₈ := Chord.right Z.ab (hb.trans (W.band_lt o
    (by decide : rootIndex 3 false < rootIndex 4 false))) Z.y.le
  have h₉ := (dist_small Z.ab (hb.trans (W.band_lt o
    (by decide : rootIndex 3 false < rootIndex 6 false)))).2.le
  rw [W.ratio_odd, W.ratio_even, W.ratio_even]
  calc
    _ ≤ f (g 2 true) * f B.x * f (g 6 true) * (f (g 0 true) * f (g 4 true) * f (g 5 false)) *
        (f B.τ * f B.x * f B.y * 1) := by
      unfold f g
      gcongr <;> first | assumption | unfold Chord.dist; positivity
    _ = _ := by dsimp only [f, g]; ring

end Bands

end
end SPR.N8.Head11
