import SPR.N8.Infinity.Factors

/-!
# Actual heights for the common infinity configurations

The direct height includes the squared frequency. In reverse order
the sign changes while the row order reverses. In both cases the
first height is positive. The equations hold without division by a
possibly vanishing axis.
-/

namespace SPR.N8.Infinity

open Polynomial SPR.General SPR.General.RadiusBound View

noncomputable section

variable {K : Box 8} {b : ℝ[X]} {p q : ℕ} (S : FiniteSystem K b .infinity p q)

/-- Height in the convention T = h G and A = -h B. -/
def height (r : Fin 8) : ℝ :=
  let d := turnGrid p
  let s := idx (m := 8) d r
  if d then -S.rows.h s else S.rows.x s * S.rows.h s

private theorem parity (d : Bool) (r : Fin 8) :
    (!PhaseChart.infinity.up (idx (m := 8) d r)) = (d != (r.val % 2 == 1)) := by
  cases d <;> fin_cases r <;> decide

theorem signs (r : Fin 8) : Signed (r.val % 2 == 1) (height S r) := by
  have h := S.rows.sign (idx (m := 8) (turnGrid p) r)
  rw [parity (turnGrid p) r] at h
  simp only [height]
  cases hd : turnGrid p <;> rw [hd] at h
  · rw [if_neg (by decide : false ≠ true)]
    have hh := Signed.pos_mul (S.rows.pos (idx (m := 8) false r)) h
    cases he : (r.val % 2 == 1) <;> rw [he] at hh <;> exact hh
  · rw [if_pos rfl]
    cases he : (r.val % 2 == 1) <;> rw [he] at h
    · exact neg_pos.mpr h
    · exact neg_neg_of_pos h

theorem readings (r : Fin 8) :
    (A K (turnGrid p) (first r)).eval (point S r) =
        -(height S r) * (B b (turnGrid p)).eval (point S r) ∧
      (T K (turnGrid p) (second r)).eval (point S r) =
        height S r * (G b (turnGrid p)).eval (point S r) := by
  have ha := S.rows.even (idx (m := 8) (turnGrid p) r)
  have ht := S.rows.odd (idx (m := 8) (turnGrid p) r)
  obtain ⟨he,ho⟩ := incidence p q (allowed S) r
  rw [he] at ha
  rw [ho] at ht
  have h₁ : (evenAxis b).natDegree ≤ 3 := evenAxis_degree_le (seven S).le
  have h₂ : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le (seven S).le
  simp only [height,point]
  cases hd : turnGrid p
  · simp only [hd,A,B,G,T,coord,Bool.false_eq_true,↓reduceIte,eval_X,eval_mul] at ha ht ⊢
    erw [ha,ht]
    constructor <;> ring!
  · have hp := S.rows.pos (idx true r)
    simp only [hd,A,B,G,T,coord,↓reduceIte,eval_neg,reflected h₁ hp,reflected h₂ hp,
      reflected (end_degree K _).1 hp,reflected (end_degree K _).2 hp] at ha ht ⊢
    erw [ha,ht]
    constructor
    · ring!
    · field_simp
      ring!

end
end SPR.N8.Infinity
