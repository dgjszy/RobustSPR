import SPR.N8.Grid33.Basic

/-!
# The signs and exact equation in each selected row, including zero
-/

namespace SPR.N8.Grid33

noncomputable section

open Polynomial General General.RadiusBound Five


variable {K : Box 8} (u : Shift.Run K)

/-- Only lower rows are divided by the frequency coordinate. -/
def ev (e : Bool) (t : ℝ) :=
  if e then u.F.eval t else (Shift.quotient u.base.stable).eval t

/-- In this convention e and v are the signs of the corresponding
numerator axes, and o denotes a negative height. -/
structure Row (e v o : Bool) (t : ℝ) : Prop where
  P : Signed e (u.P.eval t)
  Q : Signed v (u.Q.eval t)
  E : Signed ((!v) != o) (ev u e t)
  H : Signed (e != o) ((u.H v).eval t)
  read : u.P.eval t * ev u e t + (if e then t else 1) * u.Q.eval t *
    (u.H v).eval t = 0

variable {u} (g : u.Grid)

theorem alt (j : Fin 9) : Signed (j.val % 2 == 1) (g.height j) := by
  have hh := g.sign j
  fin_cases j <;> norm_num [Signed] at hh ⊢ <;> exact hh

theorem row (j : Fin 9) {e v : Bool} (he : u.sideE j = e) (hv : u.sideH j = v) :
    Row u e v (j.val % 2 == 1) (g.x j) := by
  subst e v
  have hp : Signed (u.sideE j) (u.P.eval (g.x j)) := (u.finite_signs (g.limit j)).1
  have hq : Signed (u.sideH j) (u.Q.eval (g.x j)) := (u.finite_signs (g.limit j)).2
  have hq' : Signed (!u.sideH j) (-u.Q.eval (g.x j)) := by
    cases h : u.sideH j
    · rw [h] at hq
      exact neg_neg_of_pos hq
    · rw [h] at hq
      exact neg_pos.mpr hq
  have h₁ : ev u (u.sideE j) (g.x j) = -u.Q.eval (g.x j)*g.height j :=
    (g.readings j).1
  have h₂ : (if u.sideE j then g.x j else 1) * (u.H (u.sideH j)).eval (g.x j) =
      u.P.eval (g.x j)*g.height j := (g.readings j).2
  have hs : 0 < (if u.sideE j then g.x j else 1) := by
    split
    · rename_i h
      exact (g.nonneg j).lt_of_ne fun hz => by
        rw [g.lower_at_zero hz.symm] at h
        contradiction
    · exact one_pos
  refine ⟨hp,hq,?_,?_,?_⟩
  · rw [h₁]
    exact hq'.mul (alt g j)
  · have hh := hp.mul (alt g j)
    rw [← h₂] at hh
    unfold Signed at hh ⊢
    split at hh <;> rename_i h <;> simp only [h, ↓reduceIte]
    · exact neg_of_mul_neg_right hh hs.le
    · exact pos_of_mul_pos_right hh hs.le
  · rw [h₁,mul_comm (if u.sideE j then g.x j else 1),mul_assoc _ _ ((u.H _).eval _),h₂]
    ring

end
end SPR.N8.Grid33
