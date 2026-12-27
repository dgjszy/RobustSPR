import SPR.N9.Bands.Forms

/-!
# Degree and endpoint reserves of the five comparisons

The original polynomial retains a zero at the origin when the constant
coefficient is missing. A missing top coefficient lowers the degree
bound independently. No equality case of either bound needs division.
-/

namespace SPR.N9

open Polynomial SPR.General SPR.General.Loss SPR.General.RadiusBound

variable {K : Box 9} {b : ℝ[X]} {d : Pattern}

namespace Realization

variable (R : Realization K b d)

include R

theorem missing_zero : d.chart.zero ↔ b.coeff 0 = 0 :=
  R.mode.left.trans R.canonical.1

theorem missing_top : d.chart.top ↔ b.coeff 9 = 0 :=
  R.mode.right.trans R.canonical.2

theorem positive_zero (hz : d.chart.zero = false) : 0 < b.coeff 0 := by
  have hn : b.coeff 0 ≠ 0 := fun he ↦ Bool.false_ne_true (hz.symm.trans (R.missing_zero.mpr he))
  have ha := corner_mem K false false
  have hp := nonnegative_rows R.ref.stable R.ref.degree R.ref.weak _
    (K.compactRow_mem ha (u := 0) ⟨le_rfl,zero_le_one⟩)
  rw [rowDot_compactRow_zero,Fin.val_zero] at hp
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hp (coeff_zero_pos R.ref.stable ha)) hn.symm

theorem positive_top (ht : d.chart.top = false) : 0 < b.coeff 9 := by
  have he : b.coeff 9 ≠ 0 := fun h ↦ Bool.false_ne_true (ht.symm.trans (R.missing_top.mpr h))
  exact R.ref.coeff_pos (by decide) (le_natDegree_of_ne_zero he)

end Realization

namespace Bands

theorem block_degree (h : Reference K b) (odd : Bool) {top : Bool}
    (ht : top → b.coeff 9 = 0) : (block b odd).natDegree + top.toNat ≤ 5 := by
  cases odd
  · have hd : (block b false).natDegree ≤ 4 := evenAxis_degree_le h.degree
    cases top <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
  change (X * oddAxis b).natDegree + top.toNat ≤ 5
  have hm : (X * oddAxis b).natDegree ≤ (X : ℝ[X]).natDegree + (oddAxis b).natDegree :=
    natDegree_mul_le
  rw [natDegree_X] at hm
  cases top
  · have hd : (oddAxis b).natDegree ≤ 4 := oddAxis_degree_le h.degree
    exact hm.trans (by omega)
  · have hd : (oddAxis b).natDegree ≤ 3 := oddAxis_degree_le (degree_eight h (ht rfl)).le
    change (X * oddAxis b).natDegree + 1 ≤ 5
    omega

theorem pair_degree (K : Box 9) (odd : Bool) : (pair K odd).natDegree ≤ 8 := by
  have he (u : Bool) : (edge K odd u).natDegree ≤ 4 := by
    have ha := (corner_mem K u u).2.1.le
    cases odd
    · exact evenAxis_degree_le ha
    · exact oddAxis_degree_le ha
  exact (natDegree_mul_le ..).trans (add_le_add (he false) (he true))

theorem edgeSum_degree (K : Box 9) (odd : Bool) : (edgeSum K odd).natDegree ≤ 4 := by
  have he (u : Bool) : (edge K odd u).natDegree ≤ 4 := by
    have ha := (corner_mem K u u).2.1.le
    cases odd
    · exact evenAxis_degree_le ha
    · exact oddAxis_degree_le ha
  exact (natDegree_add_le ..).trans (max_le (he false) (he true))

theorem side_degree (h : Reference K b) (odd v : Bool) {top : Bool}
    (ht : top → b.coeff 9 = 0) :
    (side K b odd v).natDegree + top.toNat ≤ 13 := by
  have h₁ := (natDegree_mul_le ..).trans
    (add_le_add (le_refl (block b odd).natDegree) (pair_degree K odd))
  have h₂ := (natDegree_mul_le ..).trans (add_le_add
    ((natDegree_mul_le ..).trans (add_le_add (le_refl (block b (!odd)).natDegree)
      (edge_degree h.stable (!odd) v).le)) (edgeSum_degree K odd))
  have hm := (natDegree_add_le ..).trans (max_le_max h₁ h₂)
  have := block_degree h odd ht
  have := block_degree h (!odd) ht
  unfold side
  omega

theorem joint_degree (h : Reference K b) {top : Bool} (ht : top → b.coeff 9 = 0) :
    (joint K b).natDegree + top.toNat ≤ 17 := by
  have ht' (odd : Bool) :
      (block b odd * pair K odd * edgeSum K (!odd)).natDegree ≤
        (block b odd).natDegree + 8 + 4 :=
    (natDegree_mul_le ..).trans (add_le_add
      ((natDegree_mul_le ..).trans (add_le_add le_rfl (pair_degree K odd)))
      (edgeSum_degree K (!odd)))
  have hh : (joint K b).natDegree ≤ max ((block b false).natDegree + 8 + 4)
      ((block b true).natDegree + 8 + 4) :=
    (natDegree_add_le ..).trans (max_le_max (ht' false) (ht' true))
  have := block_degree h false ht
  have := block_degree h true ht
  omega

theorem block_zero (hz : b.coeff 0 = 0) (odd : Bool) : (block b odd).eval 0 = 0 := by
  cases odd
  · change (evenAxis b).eval 0 = _
    rw [← coeff_zero_eq_eval_zero,coeff_evenAxis]
    simp [hz]
  · simp [block]

theorem side_zero (K : Box 9) (hz : b.coeff 0 = 0) (odd v : Bool) :
    (side K b odd v).eval 0 = 0 := by simp only [side,eval_add,eval_mul,block_zero hz,zero_mul,
      add_zero]

theorem joint_zero (K : Box 9) (hz : b.coeff 0 = 0) :
    (joint K b).eval 0 = 0 := by simp only [joint,eval_add,eval_mul,block_zero hz,zero_mul,
      add_zero]

end Bands
end SPR.N9

