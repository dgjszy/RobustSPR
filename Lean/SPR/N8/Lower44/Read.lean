import SPR.N8.Lower44.Normal

/-!
# The two terminal upper contacts
-/

namespace SPR.N8.Lower44

open Polynomial

noncomputable section

open Five General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K} {o b : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o b t a u v x y m p)

theorem last_contacts :
    let A := place R h
    (View.spectrum K W.poly o true b).eval A.m = 0 ∧
    (View.spectrum K W.poly o true true).eval A.p = 0 := by
  have hm := W.atNode_zero o m
  have hp := W.atNode_zero o p
  obtain ⟨_,_,uv,xy,mp,ct,ca,cu,cv,cx,cy,cm,cp,st,sa,su,sv,sx,sy,sm,sp⟩ := h
  dsimp only at hm hp
  rw [cm] at hm
  rw [cp] at hp
  exact ⟨by cases b <;> exact hm,hp⟩

end
end SPR.N8.Lower44

