import SPR.N8.TailPeak.Physical

/-!
# Turning five central readings and the two upper contacts into a frame
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Five

def frameOf (B : Data) (h : Touch B true) (jm : B.j < B.m) : Frame :=
  Frame.ofCubic B.toLayout B.L B.D B.E B.γ B.δ B.gp B.dp B.dd B.dw B.ew jm B.left B.right
    (show 0 < B.H.eval B.m + B.D.eval B.m ∧ B.q B.m + B.δ * B.X B.m * B.E.eval B.m = 0 from h).2
    B.end_at

/-- The retained contact and the chord sign from the true bands. -/
structure Late (B : Data) : Prop where
  hit : Touch B true
  jm : B.j < B.m
  chord : B.m*B.p < B.h*B.l

open General General.RadiusBound Five View Chord

variable {K : Box 8} {W : Witness K} {o : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o true t a u v x y m p)

theorem late {B : Data} (hp : B.toLayout = place R h) (hh : Touch B true) : Late B := by
  have hj : B.j < B.m := by
    rw [hp]
    apply (R.compare o m 5).1.mpr
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := h
    rw [cm]
    decide
  exact ⟨hh,hj,product R h (frameOf B hh hj) hp⟩

end
end SPR.N8.TailPeak
