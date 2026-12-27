import SPR.N9.FourValues.Pencil

/-!
# Recover both weak blocks from the four original pairs of values and slopes

A single determinant factor scales all four spectra. In particular, zeros
of any multiplicity and the sign on the whole positive half-line survive.
-/
namespace SPR.N9.FourValues.Site
noncomputable section
open Polynomial Shift

variable {D : Data} (u : Fin 4 → Site D)

def values (i : Fin 4) := -(pencil u (u i).t).det * (u i).value

def cubic : ℝ[X] := Lagrange.interpolate Finset.univ (fun i => (u i).t) (values u)

theorem sample (h : D.Valid) (i : Fin 4) :
    (D.P true).coeff 4 * values u i = (block u u).det * (D.P false).eval (u i).t := by
  have he := live_pin h (u i).pin
  change Xval D (u i).t * (u i).value = -(D.P false).eval (u i).t at he
  rw [values,← mul_assoc,mul_neg,recover u h,neg_mul,mul_assoc,he,mul_neg,neg_neg]

theorem restore (h : D.Valid) (ht : StrictMono fun i => (u i).t) :
    C ((D.P true).coeff 4) * cubic u = C (block u u).det * D.P false := by
  have hi := ht.injective.injOn (s := ↑(Finset.univ : Finset (Fin 4)))
  have hd : (D.P false).degree < ↑(Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (h.lo.trans_lt (by decide : 3 < 4)))
  have he : D.P false = Lagrange.interpolate Finset.univ (fun i => (u i).t)
      (fun i => (D.P false).eval (u i).t) :=
    Lagrange.eq_interpolate_of_eval_eq _ hi hd fun _ _ => rfl
  conv => rhs; rw [he]
  rw [cubic,Lagrange.interpolate_apply,Lagrange.interpolate_apply,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_assoc,← C_mul,← C_mul,sample u h]

/-- Evaluated directly from the data of the true axes. -/
def bill (a b : Bool) (z : ℝ) :=
  (cubic u).eval z * (D.A false a).eval z +
  (pencil u z).det * (D.A true b).eval z

theorem same (h : D.Valid) (ht : StrictMono fun i => (u i).t)
    (a b : Bool) (z : ℝ) :
    (D.P true).coeff 4 * bill u a b z = (block u u).det * (D.Q a b).eval z := by
  have hv := congrArg (eval z) (restore u h ht)
  simp only [eval_mul,eval_C] at hv
  rw [bill,mul_add,← mul_assoc,← mul_assoc,hv,recover u h,Data.Q,eval_add,eval_mul,eval_mul]
  unfold Xval
  ring

theorem nonnegative (h : D.Valid) (hp : 0 < (D.P false).coeff 3)
    (ht : StrictMono fun i => (u i).t) (a b : Bool) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ bill u a b z := by
  apply nonneg_of_mul_nonneg_right _ h.lead
  rw [same u h ht]
  exact mul_nonneg (positive u h hp ht).le ((h.sheet a b).nonneg z hz)

theorem zero (h : D.Valid) (ht : StrictMono fun i => (u i).t) {r : ℕ} {b : Bool}
    (a : Pin D r b) : bill u (choice false r) (choice true r) a.t = 0 := by
  apply mul_left_cancel₀ h.lead.ne'
  rw [same u h ht,a.zero _ _ rfl rfl,mul_zero,mul_zero]

end
end SPR.N9.FourValues.Site
