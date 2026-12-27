import SPR.General.Loss.Spectrum

/-!
# Two physical denominators never cover a failure support

The product of their compact spectra has degree at most `2 * n`. At
an interior node it needs a double zero if either member makes contact.
At a selected endpoint both factors vanish. Thus there must be an
interior node missed by both members. No assumption on missing ends or
on the individual widths is used.
-/

namespace SPR.General.Loss

open Polynomial Set

variable {n : ℕ} {K : Box n} {a b c : ℝ[X]}

/-- Degree cost of a set of distinct marked double roots. -/
theorem square_cost {ι : Type*} [Fintype ι] {p : ℝ[X]} {x : ι → ℝ}
    (hp : p ≠ 0) (hx : Function.Injective x)
    (h : ∀ i, (X - C (x i)) ^ 2 ∣ p) :
    2 * Fintype.card ι ≤ p.natDegree := by
  classical
  let f (i : ι) := (X - C (x i))^2
  have hdiv : (∏ i, f i) ∣ p := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx.ne hij)).isUnit
      exact hcop.pow
    · exact fun i _ ↦ h i
  have hm (i : ι) : (f i).Monic := (monic_X_sub_C (x i)).pow _
  have hd : (∏ i, f i).natDegree = 2 * Fintype.card ι := by
    rw [natDegree_prod_of_monic (s := Finset.univ) (f := f) (fun i _ ↦ hm i)]
    simp [f,natDegree_pow,mul_comm]
  exact hd ▸ natDegree_le_of_dvd hdiv hp

theorem Row.product_square (R : Row K b) (h : Reference K b) (ha : K.Contains a)
    (hc : K.Contains c)
    (he : R.coord ∈ Ioo (0 : ℝ) 1 →
      (spectrum n a b).eval R.coord = 0 ∨ (spectrum n c b).eval R.coord = 0) :
    (X - C R.coord)^2 ∣ spectrum n a b * spectrum n c b := by
  by_cases hi : R.coord ∈ Ioo (0 : ℝ) 1
  · rcases he hi with hz | hz
    · exact dvd_mul_of_dvd_left (interior_square (fun _ ↦ h.nonnegative ha) hi hz) _
    · exact dvd_mul_of_dvd_right (interior_square (fun _ ↦ h.nonnegative hc) hi hz) _
  · have hend : R.coord = 0 ∨ R.coord = 1 := by
      rcases eq_or_lt_of_le R.axis.1 with h₀ | h₀
      · exact Or.inl h₀.symm
      exact Or.inr (R.axis.2.eq_or_lt.resolve_right (fun h₁ ↦ hi ⟨h₀,h₁⟩))
    rw [pow_two]
    exact mul_dvd_mul (dvd_iff_isRoot.mpr (R.shared_zero h ha hend))
      (dvd_iff_isRoot.mpr (R.shared_zero h hc hend))

namespace Alternating

variable (A : Alternating K b)

/-- A *single* interior support point where both chosen members are strict. -/
theorem escape (h : Reference K b) (ha : K.Contains a) (hc : K.Contains c) :
    ∃ i, A.nodes i ∈ Ioo (0 : ℝ) 1 ∧ 0 < (spectrum n a b).eval (A.nodes i) ∧
      0 < (spectrum n c b).eval (A.nodes i) := by
  classical
  by_contra hf
  have hn := mul_ne_zero (h.spectrum_ne ha) (h.spectrum_ne hc)
  have hd := (natDegree_mul_le ..).trans (add_le_add (spectrum_degree n a b)
    (spectrum_degree n c b))
  have hh : 2 * Fintype.card (Fin (n + 1)) ≤ n + n := by
    refine (square_cost hn A.ordered.injective ?_).trans hd
    intro i
    apply (A.row i).product_square h ha hc
    intro hi
    by_contra! he
    exact hf ⟨i,hi,lt_of_le_of_ne (h.nonnegative ha (A.row i).axis) (Ne.symm he.1),
      lt_of_le_of_ne (h.nonnegative hc (A.row i).axis) (Ne.symm he.2)⟩
  rw [Fintype.card_fin] at hh
  omega

/-- The selected physical denominators at interior nodes cannot belong to any
prescribed set of two members. -/
theorem third_source (h : Reference K b) (ha : K.Contains a) (hc : K.Contains c) :
    ∃ i, A.nodes i ∈ Ioo (0 : ℝ) 1 ∧ (A.row i).den ≠ a ∧ (A.row i).den ≠ c := by
  obtain ⟨i,hi,ha',hc'⟩ := A.escape h ha hc
  have hz := (A.row i).tight h
  refine ⟨i,hi,?_,?_⟩
  · rintro rfl
    exact ha'.ne' hz
  · rintro rfl
    exact hc'.ne' hz

end Alternating
end SPR.General.Loss

