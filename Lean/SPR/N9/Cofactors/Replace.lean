import SPR.N9.Cofactors.Table

/-!
# A single column replacement recovers all signed minors

For a positive left null vector and nine independent initial columns,
replace the last column by the first coordinate vector. The new matrix
is nonsingular. Its Cramer solves compare all minors to one fixed mass.
-/
namespace SPR.N9.StaticEnd.Grid
noncomputable section
open Matrix

variable {A : Mat} {m : Vec}

/-- The first nine columns form an independent family. -/
def independentNine (A : Mat) : Prop :=
  ∀ x : Vec, x 9 = 0 → A *ᵥ x = 0 → x = 0

/-- One vector annihilates every column. -/
def annihilates (A : Mat) (m : Vec) : Prop :=
  ∀ x : Vec, ∑ i, m i * (A *ᵥ x) i = 0

theorem annihilates.det (h : annihilates A m) (hp : 0 < m 0) : A.det = 0 := by
  have he := h (A.cramer (Pi.single 0 1))
  rw [mulVec_cramer] at he
  simpa [Pi.single_apply, hp.ne', mul_eq_zero] using he

theorem replace_action (A : Mat) (x y : Vec) (i : Fin 10) :
    (A.updateCol 9 y *ᵥ x) i = (A *ᵥ x) i + (y i - A i 9) * x 9 := by
  unfold mulVec dotProduct
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (9 : Fin 10)),
    ← Finset.add_sum_erase _ (fun j => A i j * x j) (Finset.mem_univ (9 : Fin 10))]
  have he : ∑ j ∈ Finset.univ.erase (9 : Fin 10), A.updateCol 9 y i j * x j =
      ∑ j ∈ Finset.univ.erase (9 : Fin 10), A i j * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [updateCol_ne (Finset.ne_of_mem_erase hj)]
  simp only [he, updateCol_self]
  ring

theorem annihilates.replace (h : annihilates A m) (k : Fin 10) (x : Vec) :
    ∑ i, m i * (A.updateCol 9 (Pi.single k 1) *ᵥ x) i = m k * x 9 := by
  have hz := h (Pi.single 9 1)
  have hz' : ∑ i, m i * A i 9 = 0 := by
    simpa [mulVec, dotProduct, Pi.single_apply] using hz
  simp_rw [replace_action, mul_add, ← mul_assoc, mul_sub]
  rw [Finset.sum_add_distrib, h x, zero_add, ← Finset.sum_mul, Finset.sum_sub_distrib, hz']
  simp [Pi.single_apply]

theorem nonzero_minor (h : annihilates A m) (ha : independentNine A)
    {k : Fin 10} (hp : 0 < m k) : signedMinor A k ≠ 0 := by
  rw [signedMinor, cramer_apply]
  intro hz
  obtain ⟨x,hx,he⟩ := exists_mulVec_eq_zero_iff.mpr hz
  have hn := h.replace k x
  rw [he] at hn
  have hl : x 9 = 0 :=
    (mul_eq_zero.mp (show m k * x 9 = 0 by simpa using hn.symm)).resolve_left hp.ne'
  apply hx
  apply ha x hl
  ext i
  have hi := congrFun he i
  simpa [replace_action, hl] using hi

theorem ratio_minor (h : annihilates A m) (k i : Fin 10) :
    signedMinor A k * m i = m k * signedMinor A i := by
  let U := A.updateCol 9 (Pi.single k 1)
  have he := h.replace k (U.cramer (Pi.single i 1))
  change ∑ j, m j * (U *ᵥ U.cramer (Pi.single i 1)) j = m k * signedMinor U i at he
  rw [mulVec_cramer, show signedMinor U i = _ from unchanged A (Pi.single k 1) i] at he
  rw [show signedMinor A k = U.det from cramer_apply A (Pi.single k 1) 9]
  simpa [Pi.single_apply, mul_comm] using he

attribute [local irreducible] signedMinor in
theorem same_orientation (h : annihilates A m) (ha : independentNine A)
    (hp : ∀ k, 0 < m k) (i : Fin 10) : 0 < signedMinor A 0 * signedMinor A i := by
  refine pos_of_mul_pos_right ?_ (hp 0).le
  rw [mul_left_comm, ← ratio_minor h, ← mul_assoc, ← sq]
  exact mul_pos (sq_pos_of_ne_zero (nonzero_minor h ha (hp 0))) (hp i)

end
end SPR.N9.StaticEnd.Grid
