import SPR.General.Loss.Corner

/-!
# Both ordinary widths, including singleton coefficients

A Boolean parity selects the imaginary channel when true. Its high and
low polynomial endpoints are simultaneous physical corners. The difference
has exactly the original nonnegative ordinary coefficient lengths.
-/

namespace SPR.General.Loss

open Polynomial RadiusBound

noncomputable section

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

def axial (odd : Bool) (a : ℝ[X]) : ℝ[X] :=
  if odd then oddAxis a else evenAxis a

def edge (K : Box n) (odd high : Bool) : ℝ[X] :=
  axial odd (corner K high high)

def width (K : Box n) (odd : Bool) : ℝ[X] :=
  edge K odd true - edge K odd false

theorem axial_coeff (odd : Bool) (a : ℝ[X]) (k : ℕ) :
    (axial odd a).coeff k = (-1)^k * a.coeff (2*k + odd.toNat) := by
  cases odd
  · exact coeff_evenAxis a k
  · exact coeff_oddAxis a k

theorem coincident_top {a c : ℝ[X]} (ha : K.Contains a) (hc : K.Contains c)
    {j : ℕ} (hj : n ≤ j) : a.coeff j = c.coeff j := by
  rcases eq_or_lt_of_le hj with rfl | h
  · rw [coeff_top ha,coeff_top hc]
  rw [coeff_eq_zero_of_natDegree_lt (ha.2.1.trans_lt h),
    coeff_eq_zero_of_natDegree_lt (hc.2.1.trans_lt h)]

theorem axial_corner (K : Box n) (odd e o : Bool) :
    axial odd (corner K e o) = edge K odd (if odd then o else e) := by
  ext k
  rw [edge,axial_coeff,axial_coeff]
  congr 1
  by_cases hk : 2*k + odd.toNat < n
  · let j : Fin n := ⟨2*k + odd.toNat,hk⟩
    change (corner K e o).coeff j = (corner K _ _).coeff j
    rw [corner_coeff,corner_coeff]
    cases odd
    · have he : j.val % 2 = 0 := by dsimp [j]; omega
      simp only [he,if_true,Bool.false_eq_true,if_false]
    · have ho : j.val % 2 ≠ 0 := by dsimp [j]; omega
      simp only [if_neg ho,if_true]
  exact coincident_top (corner_mem _ _ _) (corner_mem _ _ _) (le_of_not_gt hk)

theorem corner_even (K : Box n) (e o : Bool) :
    evenAxis (corner K e o) = edge K false e := axial_corner K false e o

theorem corner_odd (K : Box n) (e o : Bool) :
    oddAxis (corner K e o) = edge K true o := axial_corner K true e o

theorem width_coeff (K : Box n) (odd : Bool) (k : ℕ) :
    (width K odd).coeff k =
      if hk : 2*k + odd.toNat < n then
        K.upper ⟨2*k + odd.toNat,hk⟩ - K.lower ⟨2*k + odd.toNat,hk⟩ else 0 := by
  rw [width,coeff_sub,edge,edge,axial_coeff,axial_coeff]
  split
  · next hk =>
      let j : Fin n := ⟨2*k + odd.toNat,hk⟩
      change (-1)^k * (corner K true true).coeff j - (-1)^k * (corner K false false).coeff j =
        K.upper j - K.lower j
      have hj : j.val / 2 = k := by cases odd <;> dsimp [j] <;> omega
      rw [corner_coeff,corner_coeff,hj]
      rcases Nat.mod_two_eq_zero_or_one k with h | h
      · simp [h,(Nat.even_iff.mpr h).neg_one_pow]
      · simp [h,(Nat.odd_iff.mpr h).neg_one_pow,sub_eq_add_neg,add_comm]
  · next hk =>
      rw [coincident_top (corner_mem K true true) (corner_mem K false false)
        (le_of_not_gt hk),sub_self]

theorem width_nonneg (K : Box n) (odd : Bool) (k : ℕ) : 0 ≤ (width K odd).coeff k := by
  rw [width_coeff]
  split
  · exact sub_nonneg.mpr (K.ordered _)
  · exact le_rfl

/-- Positivity holds for all positive squared frequencies as soon as a
single ordinary interval of this parity has positive length. -/
theorem Reference.edge_lt (h : Reference K b) (odd : Bool) {t : ℝ} (ht : 0 < t) :
    (edge K odd false).eval t < (edge K odd true).eval t := by
  have ha : Active K odd.toNat := by
    cases odd
    · exact h.even
    · exact h.odd
  obtain ⟨j,hj,hp⟩ := ha
  let k := j.val / 2
  have he : 2*k + odd.toNat = j.val := by dsimp [k]; omega
  have hk : 2*k + odd.toNat < n := he ▸ j.isLt
  have hh : 0 < (width K odd).coeff k := by
    rw [width_coeff,dif_pos hk,show (⟨_,hk⟩ : Fin n) = j by exact Fin.ext he]
    exact sub_pos.mpr hp
  have hw : 0 < (width K odd).eval t := by
    rw [eval_eq_sum_range]
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (width_nonneg K odd i)
      (pow_nonneg ht.le _)) ?_
    exact ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hh.ne')),
      mul_pos hh (pow_pos ht _)⟩
  rwa [width,eval_sub,sub_pos] at hw

end
end SPR.General.Loss

