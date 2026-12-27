import SPR.N9.Residues.Shape

/-!
# The sign of two interior linear factors times an increasing coefficient
-/
namespace SPR.N9.Residues
noncomputable section

open Set

def grows (a b : ℝ) (f : ℝ → ℝ) :=
  ∀ t ∈ Icc a b, DifferentiableAt ℝ f t ∧ 0 ≤ deriv f t

def paired (u v : ℝ) (f : ℝ → ℝ) (t : ℝ) := (u - t) * (v - t) * f t

variable {a b u v t : ℝ} {f g : ℝ → ℝ}

theorem pair_deriv (u v : ℝ) (h : DifferentiableAt ℝ f t) :
    HasDerivAt (paired u v f)
      ((-(v - t) - (u - t)) * f t + (u - t) * (v - t) * deriv f t) t := by
  convert! (((hasDerivAt_id' t).const_sub u).mul
    ((hasDerivAt_id' t).const_sub v)).mul h.hasDerivAt using 1
  simp only [Pi.mul_apply]
  ring

theorem third_add (hab : a < b) (hf : grows a b f) (hg : grows a b g) (u v w : ℝ) :
    third a b (fun t => paired u v f t + paired u w g t) =
      third a b (paired u v f) + third a b (paired u w g) := by
  have h (t : ℝ) (ht : t ∈ Icc a b) :=
    ((pair_deriv u v (hf t ht).1).differentiableAt.hasDerivAt.add
      (pair_deriv u w (hg t ht).1).differentiableAt.hasDerivAt).deriv
  unfold third
  erw [h a (left_mem_Icc.mpr hab.le),h b (right_mem_Icc.mpr hab.le)]
  ring

theorem third_nonneg (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (h : grows a b f) :
    0 ≤ third a b (paired u v f) := by
  have hab := hu.1.trans hu.2
  have hm : MonotoneOn f (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (h x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (h x (interior_subset hx)).2)
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  rw [third,(pair_deriv u v (h a ha).1).deriv,(pair_deriv u v (h b hb).1).deriv]
  have hi := sub_nonneg.mpr hu.1
  have hj := sub_nonneg.mpr hv.1
  have hk := sub_nonneg.mpr hu.2
  have hl := sub_nonneg.mpr hv.2
  have he := mul_nonneg (add_nonneg (mul_nonneg hi hl) (mul_nonneg hj hk))
    (sub_nonneg.mpr (hm ha hb hab))
  have ht := sub_nonneg.mpr hab
  unfold paired
  linarith only [he,mul_nonneg ht (mul_nonneg (mul_nonneg hi hj) (h a ha).2),
    mul_nonneg ht (mul_nonneg (mul_nonneg hk hl) (h b hb).2)]

end
end SPR.N9.Residues
