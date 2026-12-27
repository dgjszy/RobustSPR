import SPR.N8.Five.Actual

/-!
# Actual endpoint geometry for an initial 011 and middle 3344
-/

namespace SPR.N8.Head11

open Polynomial

noncomputable section

open General General.RadiusBound Five View Chord

/-- The three contacts on the lower corner determine the same residual
used on the initial and middle chords. -/
structure Bands {K : Box 8} (W : Witness K) (o : Bool) (B : Data) (b : ℝ) : Prop where
  ab : B.a < b
  bc : b < B.c
  τ : W.band o 0 false < B.τ
  a : B.a < W.band o 0 true
  b₁ : W.band o 1 false < b
  x : B.x < W.band o 3 false
  y : W.band o 4 false < B.y
  c : B.c ≤ W.band o 2 true
  d : B.d ≤ W.band o 4 true
  j : B.j ≤ W.band o 6 true
  n : W.band o 2 false ≤ B.d
  g : B.y < W.band o 5 false
  realized : Realized W o B
  scale_pos : 0 < scale W o

variable {K : Box 8} {W : Witness K} {o : Bool}
  {t a b u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o true t a u v x y m p)

theorem layout {B : Data} (hp : B.toLayout = place R h) (hr : Realized W o B)
    (hab : a < b) (cb : cell W.chart W.left W.right o b = 1)
    (sb : source W.chart W.left W.right o b = 2) :
    Bands W o B (W.atNode o b) := by
  have hs := (amplitudes R h).2.1
  obtain ⟨_,_,uv,xy,mp,ct,ca,cu,cv,cx,cy,cm,cp,st,sa,su,sv,sx,sy,sm,sp⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hr,hs⟩
  · rw [hp]
    exact W.atNode_mono _ hab
  · rw [hp]
    exact (R.compare o b 1).2.mpr (by rw [cb]; decide)
  · rw [hp]
    have hh := W.band_cmp o t 0
    dsimp only at hh
    rw [ct,st] at hh
    exact hh.1.mpr (by decide)
  · rw [hp]
    have hh := W.band_cmp o a 0
    dsimp only at hh
    rw [ca,sa] at hh
    exact hh.2.mpr (by decide)
  · have hh := W.band_cmp o b 1
    dsimp only at hh
    rw [cb,sb] at hh
    exact hh.1.mpr (by decide)
  · rw [hp]
    have hh := W.band_cmp o x 3
    dsimp only at hh
    rw [cx,sx] at hh
    exact hh.2.mpr (by decide)
  · rw [hp]
    have hh := W.band_cmp o y 4
    dsimp only at hh
    rw [cy,sy] at hh
    exact hh.1.mpr (by decide)
  · rw [hp]
    exact R.le_band _ _ rfl
  · rw [hp]
    exact R.le_band _ _ rfl
  · rw [hp]
    exact R.le_band _ _ rfl
  · rw [hp]
    exact R.band_le _ _ rfl
  · rw [hp]
    have hh := W.band_cmp o y 5
    dsimp only at hh
    rw [cy,sy] at hh
    exact hh.2.mpr (by decide)

end
end SPR.N8.Head11
