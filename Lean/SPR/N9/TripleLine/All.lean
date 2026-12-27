import SPR.N9.TripleLine.Physical

/-!
# All six other contacts share the affine value and tangent

Use any actual pin outside the two anchor cells. In particular both
readings of the repeated cell five or seven are included.
-/
namespace SPR.N9.SixValues.Rows
noncomputable section
open Polynomial SPR.General.RadiusBound Shift FourValues TripleLine

variable {D : Data} (R : Rows D) {r : ℕ} {p : Bool}

theorem elsewhere (u : Pin D r p) (hr : 1 ≤ r) (hr' : r ≤ 7) (h₂ : r ≠ 2)
    (h₆ : r ≠ 6) : (nodeProduct R.triple).eval u.t ≠ 0 := by
  have apart {j : ℕ} {b : Bool} (v : Pin D j b) (hj : 1 ≤ j) (hk : j ≤ 7)
      (h : r ≠ j) : u.t ≠ v.t := by
    rcases lt_or_gt_of_ne h with hl | hl
    · exact (prior u v hr hk hl).ne
    · exact (prior v u hj hr' hl).ne'
  rw [eval_nodeProduct]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply sub_ne_zero.mpr
  fin_cases i
  · exact apart R.second (by decide) (by decide) h₂
  · exact apart R.third (by decide) (by decide) h₂
  · change u.t ≠ R.m.t
    unfold m
    cases R.middle with
    | inl v => exact apart v (by decide) (by decide) h₆
    | inr v => exact apart v (by decide) (by decide) h₆

def valueAt (M : R.Lines) (u : Pin D r p) :=
  M.ratio (D.A true (choice true r)) (D.A false (choice false r)) u.t

def slopeAt (M : R.Lines) (u : Pin D r p) :=
  M.slope (D.A true (choice true r)) (D.A false (choice false r)) u.t

structure Tangent (M : R.Lines) (u : Pin D r p) : Prop where
  regular : (M.den (D.A true (choice true r)) (D.A false (choice false r))).eval u.t ≠ 0
  line : M.σ * R.valueAt M u + ((D.P true).coeff 4 * u.t + M.offset) = 0
  rate : M.σ * R.slopeAt M u = -(D.P true).coeff 4

theorem tangent (M : R.Lines) (u : Pin D r p)
    (hr : 1 ≤ r) (hr' : r ≤ 7) (h₂ : r ≠ 2) (h₆ : r ≠ 6) : R.Tangent M u := by
  have hz := u.zero _ _ rfl rfl
  have hd := flat R.ok u
  unfold Data.Q at hz hd
  rw [add_comm] at hz hd
  have hn := M.nonzero hz (R.elsewhere u hr hr' h₂ h₆) (u.ne R.ok _ _ rfl)
  exact ⟨hn,M.on_line hz hn,M.same_slope hz hd hn⟩

theorem falls (M : R.Lines) {j : ℕ} {b : Bool} {u : Pin D r p} {v : Pin D j b}
    (hu : R.Tangent M u) (hv : R.Tangent M v) (h : u.t < v.t) :
    R.valueAt M v < R.valueAt M u := by
  apply lt_of_mul_lt_mul_left _ M.pos.le
  linarith only [hu.line,hv.line,mul_lt_mul_of_pos_left h R.ok.lead]

end
end SPR.N9.SixValues.Rows
