import SPR.N9.StaticEnd.Recover

/-!
# Primitivity of the shifted trial pair

The constant factor of the lower cubic cannot be dropped without
checking its leading coefficient. All four linear factors on the
first side are distinct from every root on the other side.
-/
namespace SPR.N9.StaticEnd
noncomputable section
open Polynomial Shift
variable {D : Data}

private theorem at_linear {p : ℝ[X]} {a : ℝ} (h : p.eval a ≠ 0) :
    IsCoprime (X - C a) p := by
  obtain ⟨q,hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  refine ⟨-(C (p.eval a)⁻¹ * q), C (p.eval a)⁻¹, ?_⟩
  have hi : C (p.eval a)⁻¹ * C (p.eval a) = (1 : ℝ[X]) := by
    rw [← C_mul, inv_mul_cancel₀ h, C_1]
  linear_combination C (p.eval a)⁻¹ * hq + hi

private theorem high_ne (h : D.Valid) {t : ℝ}
    (h₂ : t ≠ D.w 2) (h₄ : t ≠ D.w 4) (h₆ : t ≠ D.w 6) (h₈ : t ≠ D.w 8) :
    (D.P true).eval t ≠ 0 := by
  rw [h.hi_eval]
  exact mul_ne_zero h.lead.ne' (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr h₂) (sub_ne_zero.mpr h₄)) (sub_ne_zero.mpr h₆)) (sub_ne_zero.mpr h₈))

theorem disjoint (h : D.Valid) (hl : 0 < (D.P false).coeff 3) :
    IsCoprime (-(X * D.P false)) (-D.P true) := by
  have h₀ : (D.P true).eval 0 ≠ 0 :=
    high_ne h (h.wpos 2 (by decide) (by decide)).ne (h.wpos 4 (by decide) (by decide)).ne
      (h.wpos 6 (by decide) (by decide)).ne (h.wpos 8 (by decide) (by decide)).ne
  have hx : IsCoprime X (D.P true) := by simpa using at_linear h₀
  have hn (i j : ℕ) (hi : 2 ≤ i) (hij : i < j) (hj : j ≤ 8) := (h.mono i j hi hij hj).ne
  have h₃ := high_ne (t := D.w 3) h (hn 2 3 (by decide) (by decide) (by decide)).symm
    (hn 3 4 (by decide) (by decide) (by decide)) (hn 3 6 (by decide) (by decide) (by decide))
    (hn 3 8 (by decide) (by decide) (by decide))
  have h₅ := high_ne (t := D.w 5) h (hn 2 5 (by decide) (by decide) (by decide)).symm
    (hn 4 5 (by decide) (by decide) (by decide)).symm (hn 5 6 (by decide) (by decide) (by decide))
    (hn 5 8 (by decide) (by decide) (by decide))
  have h₇ := high_ne (t := D.w 7) h (hn 2 7 (by decide) (by decide) (by decide)).symm
    (hn 4 7 (by decide) (by decide) (by decide)).symm
    (hn 6 7 (by decide) (by decide) (by decide)).symm (hn 7 8 (by decide) (by decide) (by decide))
  have hu : IsUnit (C ((D.P false).coeff 3)) := hl.ne'.isUnit.map C
  rw [← neg_one_mul, ← neg_one_mul (D.P true), isCoprime_mul_unit_left (isUnit_one.neg)]
  apply hx.mul_left
  rw [h.lo_factor, isCoprime_mul_unit_left_left hu]
  exact ((at_linear h₃).mul_left (at_linear h₅)).mul_left (at_linear h₇)

theorem full (h : D.Valid) (hl : 0 < (D.P false).coeff 3) :
    (-(X * D.P false)).natDegree = 4 := by
  have he := h.lo.antisymm (le_natDegree_of_ne_zero hl.ne')
  have hn : D.P false ≠ 0 := by intro hz; simp [hz] at hl
  rw [natDegree_neg, natDegree_mul X_ne_zero hn, natDegree_X, he]

end
end SPR.N9.StaticEnd
