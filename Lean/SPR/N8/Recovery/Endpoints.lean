import SPR.N8.Recovery.Track
import SPR.N8.Recovery.Tail

/-!
# The two boundary equations in the same compact track

The limiting lower even side is X times a cubic. Its divided
spectrum vanishes even at a selected zero, preserving the row there.
At infinity the vanishing top term is supplemented by the value
of the next coefficient. Neither endpoint is presumed selected.
-/

namespace SPR.N8.Shift.Run.Track

open Polynomial Filter SPR.General SPR.General.RadiusBound
open scoped Topology

noncomputable section

variable {K : Box 8} {u : Run K} (g : u.Track) {j : Fin 9}

theorem last_of_one (h : g.z j = 1) : j = 8 := by
  by_contra hh
  exact (g.finite hh).ne h

theorem tail (h : g.z j = 1) :
    u.top = 0 ∧ u.tailValue (u.sideH j) = 0 := by
  have he := g.last_of_one h
  subst j
  have hl := g.limit 8
  rw [h] at hl
  exact u.escape_eq hl

theorem nonneg (hj : g.z j < 1) : 0 ≤ g.x j := u.point_nonneg (g.physical hj)

theorem lower_at_zero (hj : g.z j < 1) (h : g.x j = 0) : u.sideE j = false := by
  have hl := g.physical hj
  rw [h] at hl
  have hz := u.limit_zero hl
  rw [u.S_eval,zero_mul,zero_mul,add_zero] at hz
  cases he : u.sideE j
  · rfl
  · rw [he] at hz
    exact ((mul_pos (u.positive_at_zero hl) u.upper_zero).ne' hz).elim

theorem lower (hj : g.z j < 1) (h : u.sideE j = false) :
    (u.lowerSpectrum (u.sideH j)).eval (g.x j) = 0 := by
  have hl := g.physical hj
  rcases (g.nonneg hj).eq_or_lt with he | hp
  · have hf := g.first_of_zero hj he.symm
    subst j
    rw [← he] at hl ⊢
    exact (u.first_zero h hl).1
  · have hz := u.limit_zero hl
    rw [u.S_eval,h] at hz
    change u.P.eval _ * u.A.eval _ + _ = 0 at hz
    rw [u.factor,eval_mul,eval_X] at hz
    rw [lowerSpectrum,eval_add,eval_mul,eval_mul]
    apply mul_left_cancel₀ hp.ne'
    linear_combination hz

/-- Finite row functionals, with the lower side divided before evaluation. -/
def rowEven (j : Fin 9) := if u.sideE j then u.F.eval (g.x j)
  else (quotient u.base.stable).eval (g.x j)

/-- Only the upper even side retains the physical coordinate on its odd part. -/
def factor (j : Fin 9) := if u.sideE j then g.x j else 1

theorem factor_pos (hj : g.z j < 1) : 0 < g.factor j := by
  unfold factor
  split
  · next h => exact (g.nonneg hj).lt_of_ne (fun he ↦ by
      have hh := g.lower_at_zero hj he.symm
      simp [hh] at h)
  · exact one_pos

theorem finite_readings (hj : g.z j < 1) :
    g.rowEven j = -u.Q.eval (g.x j) * (g.factor j * u.slope j (g.x j)) ∧
    g.factor j * (u.H (u.sideH j)).eval (g.x j) =
      u.P.eval (g.x j) * (g.factor j * u.slope j (g.x j)) := by
  have hl := g.physical hj
  have hr := u.limit_readings hl
  constructor
  · unfold rowEven factor
    cases he : u.sideE j
    · have h := g.lower hj he
      rw [lowerSpectrum,eval_add,eval_mul,eval_mul,hr.2] at h
      simp only [Bool.false_eq_true,↓reduceIte,one_mul]
      apply mul_left_cancel₀ (u.limit_axes hl).1
      linear_combination h
    · have h := hr.1
      rw [he] at h
      change u.F.eval _ = _ at h
      simp only [↓reduceIte]
      linear_combination h
  · rw [hr.2]
    ring

end
end SPR.N8.Shift.Run.Track
