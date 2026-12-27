import SPR.N8.Recovery.Order
import SPR.N8.Boundary.Exclusions

/-!
# A physical grid with the lower-even row divided by its coordinate

For the first three saturated T paths the first row is at zero.
The L path allows a zero or positive first row. The same pair of
row functionals applies in both cases, with positive normalization.
-/

namespace SPR.N8.Shift.Run

open Polynomial Filter SPR.General FullPaths
open scoped Topology

noncomputable section

variable {K : Box 8} (u : Run K)

/-- Actual limits of the nine ordered contacts. -/
structure Grid where
  x : Fin 9 → ℝ
  limit : ∀ j, Tendsto (fun n ↦ u.point n j) atTop (𝓝 (x j))

/-- The four long words have a genuine finite grid after subselection. -/
theorem select_grid (hc : u.cuts ∈ initial ∨ u.cuts ∈ long) :
    0 < u.top ∧ ∃ φ : ℕ → ℕ, ∃ h : StrictMono φ, Nonempty (u.subrun h).Grid := by
  have hp : 0 < u.top :=
    hc.elim (fun h ↦ (u.initial_limit h).1) u.long_limit
  obtain ⟨φ,h,x,hx⟩ := u.select_finite hp
  exact ⟨hp,φ,h,⟨⟨x,hx⟩⟩⟩

namespace Grid

variable {u} (g : u.Grid)

theorem ordered : StrictMono g.x := u.strict_nodes g.limit

theorem nonneg (j : Fin 9) : 0 ≤ g.x j := u.point_nonneg (g.limit j)

theorem positive {j : Fin 9} (hj : j ≠ 0) : 0 < g.x j :=
  (g.nonneg 0).trans_lt (g.ordered (Fin.pos_of_ne_zero hj))

theorem at_origin (h : u.cuts ∈ initial) : g.x 0 = 0 :=
  tendsto_nhds_unique (g.limit 0) (u.initial_limit h).2

theorem lower_at_zero {j : Fin 9} (h : g.x j = 0) : u.sideE j = false := by
  have hz := u.limit_zero (g.limit j)
  rw [u.S_eval,h,zero_mul,zero_mul,add_zero] at hz
  cases he : u.sideE j
  · rfl
  · rw [he] at hz
    have hh := g.limit j
    rw [h] at hh
    exact ((mul_pos (u.positive_at_zero hh) u.upper_zero).ne' hz).elim

theorem lower_eq {j : Fin 9} (h : u.sideE j = false) :
    (u.lowerSpectrum (u.sideH j)).eval (g.x j) = 0 := by
  rcases (g.nonneg j).eq_or_lt with he | hp
  · have hj : j = 0 := by
      by_contra hn
      exact (g.positive hn).ne he
    subst j
    have hl := g.limit 0
    rw [← he] at hl ⊢
    exact (u.first_zero h hl).1
  · have hz := u.limit_zero (g.limit j)
    rw [u.S_eval,h] at hz
    change u.P.eval _ * u.A.eval _ + _ = 0 at hz
    rw [u.factor,eval_mul,eval_X] at hz
    rw [lowerSpectrum,eval_add,eval_mul,eval_mul]
    apply mul_left_cancel₀ hp.ne'
    linear_combination hz

/-- The two actual readings after the obligatory lower-row division. -/
def even (j : Fin 9) := if u.sideE j then u.F.eval (g.x j)
  else (quotient u.base.stable).eval (g.x j)

def odd (j : Fin 9) := (if u.sideE j then g.x j else 1) * (u.H (u.sideH j)).eval (g.x j)

/-- The height for the divided test. -/
def height (j : Fin 9) := (if u.sideE j then g.x j else 1) * u.slope j (g.x j)

theorem readings (j : Fin 9) :
    g.even j = -u.Q.eval (g.x j) * g.height j ∧
    g.odd j = u.P.eval (g.x j) * g.height j := by
  have hr := u.limit_readings (g.limit j)
  unfold even odd height
  constructor
  · cases he : u.sideE j
    · have h := g.lower_eq he
      rw [lowerSpectrum,eval_add,eval_mul,eval_mul,hr.2] at h
      simp only [Bool.false_eq_true,↓reduceIte,one_mul]
      apply mul_left_cancel₀ (u.limit_axes (g.limit j)).1
      linear_combination h
    · have h := hr.1
      rw [he] at h
      change u.F.eval _ = _ at h
      simp only [↓reduceIte]
      linear_combination h
  · rw [hr.2]
    ring

theorem sign (j : Fin 9) : 0 < (-1 : ℝ)^(8-j.val) * g.height j := by
  unfold height
  rw [mul_left_comm]
  apply mul_pos _ (u.slope_sign (g.limit j))
  split
  · next h => exact (g.nonneg j).lt_of_ne (fun he ↦ by
      have hh := g.lower_at_zero he.symm
      simp [hh] at h)
  · exact one_pos

end Grid
end
end SPR.N8.Shift.Run
