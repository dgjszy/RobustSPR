import SPR.N9.FourValues.Recovery

/-!
# Polynomial version of the recovered pair

Evaluate the characteristic determinant at five fixed scalars to store
it as a polynomial. These are interpolation arguments, not contact sites.
-/
namespace SPR.N9.FourValues.Site
noncomputable section
open Polynomial Shift

variable {D : Data} (u : Fin 4 → Site D)

def grid (i : Fin 5) : ℝ := i.val

def quartic : ℝ[X] :=
  Lagrange.interpolate Finset.univ grid (fun i => (pencil u (grid i)).det)

theorem restore_high (h : D.Valid) :
    C ((D.P true).coeff 4) * quartic u = C (block u u).det * D.P true := by
  have hm : StrictMono grid := by
    intro i j hlt
    change (i.val : ℝ) < j.val
    exact_mod_cast (show i.val < j.val from hlt)
  have hd : (D.P true).degree < ↑(Finset.univ : Finset (Fin 5)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      (h.hi.trans_lt (by decide : 4 < 5)))
  have he : D.P true = Lagrange.interpolate Finset.univ grid
      (fun i => (D.P true).eval (grid i)) :=
    Lagrange.eq_interpolate_of_eval_eq _ hm.injective.injOn hd fun _ _ => rfl
  conv => rhs; rw [he]
  rw [quartic,Lagrange.interpolate_apply,Lagrange.interpolate_apply,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_assoc,← C_mul,← C_mul,recover u h]
  rfl

theorem eval_quartic (h : D.Valid) (t : ℝ) :
    (quartic u).eval t = (pencil u t).det := by
  have he := congrArg (eval t) (restore_high u h)
  simp only [eval_mul,eval_C] at he
  apply mul_left_cancel₀ h.lead.ne'
  rw [he,recover u h]
  rfl

/-- Spectrum at the true upper endpoint of the axis to be reconstructed. -/
def base (b : Bool) :=
  cubic u * D.A false true + quartic u * D.A true b

/-- The candidate width enters affinely with the same cubic multiplier
for all three required rows. -/
def difference (b : Bool) (W : ℝ[X]) := base u b - cubic u * W

theorem base_eq (h : D.Valid) (ht : StrictMono fun i => (u i).t) (b : Bool) :
    C ((D.P true).coeff 4) * base u b = C (block u u).det * D.Q true b := by
  rw [base,mul_add,← mul_assoc,restore u h ht,← mul_assoc (C _) (quartic u),
    restore_high u h,Data.Q]
  ring

theorem difference_eq (h : D.Valid) (ht : StrictMono fun i => (u i).t) (b : Bool) :
    C ((D.P true).coeff 4) * difference u b (D.W false) =
      C (block u u).det * D.Q false b := by
  rw [difference,mul_sub,base_eq u h ht,← mul_assoc (C _) (cubic u),restore u h ht]
  unfold Data.Q Data.W
  ring

end
end SPR.N9.FourValues.Site
