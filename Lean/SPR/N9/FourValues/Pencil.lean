import SPR.N9.FourValues.Rank

/-!
# Reconstructing the quartic from four true readings

The shifted matrix uses the divided differences of (t-z) F/H. The
characteristic determinant is exactly the quartic up to a positive scale.
The argument works at z equal to any one of the weak roots.
-/
namespace SPR.N9.FourValues.Site
noncomputable section
open Polynomial Shift SPR.General.RadiusBound

variable {D : Data}

def value (a : Site D) := (truePoint a.pin).y

theorem tail (h : D.Valid) (a : Site D) :
    a.value = -∑ k, weight (roots D) (D.P false) k * a.basis k := by
  have he := live_pin h a.pin
  change Xval D a.t * a.value = -(D.P false).eval a.t at he
  apply mul_left_cancel₀ (show Xval D a.t ≠ 0 from (a.pin.sign true).ne)
  rw [he,mul_neg,neg_inj]
  conv => lhs; rw [numerator (roots D) (D.P false) h.hi_order.injective
    (h.lo.trans_lt (by decide : 3 < 4))]
  rw [eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_mul,eval_C,basis]
  have hn : Xval D a.t ≠ 0 := (a.pin.sign true).ne
  field_simp

theorem factor_basis (h : D.Valid) (a : Site D) (k : Fin 4) :
    (a.t-roots D k) * (D.P true).coeff 4 * a.basis k = 1 := by
  rw [basis,← mul_div_assoc,div_eq_iff (show Xval D a.t ≠ 0 from (a.pin.sign true).ne),
    factor_X h,← nodeOmit_factor (roots D) k,eval_mul,eval_sub,eval_X,eval_C]
  ring

def shifted (a b : Site D) (z : ℝ) := (a.t-z)*a.entry b+b.value

theorem shifted_sum (h : D.Valid) (a b : Site D) (z : ℝ) :
    shifted a b z = ∑ k, a.basis k *
      (((roots D k-z)*((D.P true).coeff 4 * weight (roots D) (D.P false) k))*b.basis k) := by
  rw [shifted,expansion h,tail h b,Finset.mul_sum,← sub_eq_add_neg,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination (weight (roots D) (D.P false) i * b.basis i)*factor_basis h a i

variable (u : Fin 4 → Site D)

def B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (u i).basis j
def mass (D : Data) (i : Fin 4) := (D.P true).coeff 4 * weight (roots D) (D.P false) i

theorem gram (h : D.Valid) :
    block u u = B u * Matrix.diagonal (mass D) * (B u).transpose := by
  ext i j
  rw [block,Matrix.of_apply,expansion h,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply]
  simp only [B,mass,Matrix.of_apply]
  ring

def pencil (z : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => shifted (u i) (u j) z

theorem spectrum (h : D.Valid) (z : ℝ) :
    pencil u z = B u * Matrix.diagonal (fun i => (roots D i-z)*mass D i) * (B u).transpose := by
  ext i j
  rw [pencil,Matrix.of_apply,shifted_sum h,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.mul_diagonal,Matrix.transpose_apply]
  simp only [B,mass,Matrix.of_apply]
  ring

theorem basis_nonsingular (h : D.Valid) (ht : StrictMono fun i => (u i).t) :
    (B u).det ≠ 0 := by
  let x := fun i => Xval D (u i).t
  have he : Matrix.diagonal x * B u = samples (roots D) (fun i => (u i).t) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [x,B,Matrix.of_apply,basis,samples]
    rw [mul_div_cancel₀ _ (show Xval D (u i).t ≠ 0 from ((u i).pin.sign true).ne)]
  have hn : (Matrix.diagonal x * B u).det ≠ 0 := by
    rw [he,factor_samples,Matrix.det_mul]
    exact mul_ne_zero (oriented _ ht).ne' (nonzero (roots D) h.hi_order.injective)
  rw [Matrix.det_mul] at hn
  exact right_ne_zero_of_mul hn

theorem positive (h : D.Valid) (hp : 0 < (D.P false).coeff 3)
    (ht : StrictMono fun i => (u i).t) : 0 < (block u u).det := by
  rw [gram u h,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,
    Matrix.det_transpose,mul_right_comm]
  exact mul_pos (mul_self_pos.mpr (basis_nonsingular u h ht))
    (Finset.prod_pos fun i _ => mul_pos h.lead (weights h hp i))

/-- Recover the weak quartic, including its positive leading coefficient. -/
theorem recover (h : D.Valid) (z : ℝ) :
    (D.P true).coeff 4 * (pencil u z).det = (block u u).det * Xval D z := by
  rw [spectrum u h,gram u h,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_mul_distrib,
    factor_X h,eval_nodeProduct]
  have he : (∏ i, (roots D i-z)) = ∏ i, (z-roots D i) := by
    rw [Fin.prod_univ_four,Fin.prod_univ_four]
    ring
  rw [he]
  ring

end
end SPR.N9.FourValues.Site
