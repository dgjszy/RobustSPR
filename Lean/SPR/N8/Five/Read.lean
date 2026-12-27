import SPR.N8.Five.Pattern

/-!
# True odd endpoint signs in the five-row projection
-/

namespace SPR.N8.Five

open Polynomial

noncomputable section

open General General.RadiusBound Middle View

variable {K : Box 8} {W : Witness K} {o b : Bool}
  {t a u v x y m p : Fin W.chart.rows}
  (R : W.Regular) (h : Pattern W.chart W.left W.right o b t a u v x y m p)

theorem upperTop (W : Witness K) (o : Bool) :
    (H K o false).coeff 3 + (D K o).coeff 3 < 0 := by
  rw [← View.gap,coeff_sub]
  linarith only [H_top K o W.stable true]

theorem add_odd (K : Box 8) (o : Bool) (z : ℝ) :
    (H K o false).eval z + (D K o).eval z = (H K o true).eval z := by
  rw [← eval_gap]
  ring

theorem signs :
    let A := place R h
    let L := H K o false
    let U := H K o true
    0 < L.eval A.τ ∧ 0 < L.eval A.a ∧ U.eval A.u < 0 ∧ 0 < U.eval A.v ∧
      L.eval A.x < 0 ∧ 0 < L.eval A.y ∧ U.eval A.p < 0 ∧ 0 < (H K o b).eval A.m := by
  have ht := W.actual_odd o t
  have ha := W.actual_odd o a
  have hu := W.actual_odd o u
  have hv := W.actual_odd o v
  have hx := W.actual_odd o x
  have hy := W.actual_odd o y
  have hm := W.actual_odd o m
  have hp := W.actual_odd o p
  obtain ⟨_,_,uv,xy,mp,ct,ca,cu,cv,cx,cy,cm,cp,st,sa,su,sv,sx,sy,sm,sp⟩ := h
  rw [ct,st] at ht
  rw [ca,sa] at ha
  rw [cu,su] at hu
  rw [cv,sv] at hv
  rw [cx,sx] at hx
  rw [cy,sy] at hy
  rw [cp,sp] at hp
  rw [cm,sm] at hm
  refine ⟨ht,ha,hu,hv,hx,hy,hp,?_⟩
  cases b <;> exact hm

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
end SPR.N8.Five
