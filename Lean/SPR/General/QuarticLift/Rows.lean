import SPR.General.Lift.Eventual

/-!
# Splitting the last coefficients from a row
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

/-- Discard the leading entry. -/
def rest (v : RowSpace (m + 1)) : RowSpace m := fun i ↦ v i.castSucc

/-- Last entry, with its original positive scale. -/
def top (v : RowSpace m) : ℝ := v (Fin.last m)

@[fun_prop] theorem continuous_rest : Continuous (rest (m := m)) := by
  unfold rest
  fun_prop

@[fun_prop] theorem continuous_top : Continuous (top (m := m)) := continuous_apply _

theorem peel (v : RowSpace (m + 1)) :
    polynomial v = polynomial (rest v) + C (top v) * X ^ (m + 1) := by
  simp [polynomial, Fin.sum_univ_castSucc, rest, top]

/-- The low coefficients in reversed order, evaluated near zero. -/
def back (v : RowSpace m) (w : ℂ) : ℂ :=
  ∑ i : Fin (m + 1), (v i : ℂ)* w ^ (m - i.val)

@[fun_prop] theorem continuous_back :
    Continuous (fun p : RowSpace m × ℂ ↦ back p.1 p.2) := by
  unfold back
  fun_prop

@[simp] theorem back_zero (v : RowSpace m) : back v 0 = top v := by
  unfold back
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp [top]
  · intro j _ h
    have hj : j.val < m := by
      have : j.val ≠ m := fun he ↦ h (Fin.ext he)
      omega
    simp [zero_pow (Nat.sub_ne_zero_of_lt hj)]
  · simp

theorem value_back (v : RowSpace m) {z : ℂ} (hz : z ≠ 0) :
    Segment.value (polynomial v) z = back v z⁻¹ * z ^ m := by
  simp only [polynomial, Segment.value, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_X, Complex.coe_algebraMap, back, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have h : m - i.val + i.val = m := by omega
  rw [mul_assoc, inv_pow, ← show z ^ (m - i.val) * z ^ i.val = z ^ m by rw [← pow_add, h],
    inv_mul_cancel_left₀ (pow_ne_zero _ hz)]

theorem as_row (ha : K.Contains a) :
    ∃ v ∈ Icc K.lower K.upper, polynomial v = a :=
  ⟨fun i ↦ a.coeff i, ⟨fun i ↦ (ha.2 i).1, fun i ↦ (ha.2 i).2⟩,
    numeratorPoly_eq_of_degree ha.1.le⟩

theorem member {v : RowSpace n} (hv : v ∈ Icc K.lower K.upper) :
    K.Contains (polynomial v) :=
  K.contains_polynomial v (fun i ↦ ⟨hv.1 i, hv.2 i⟩)

theorem value_continuous :
    Continuous (fun x : RowSpace n × ℂ ↦ Segment.value (polynomial x.1) x.2) := by
  simp only [Segment.value, polynomial, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_X, Complex.coe_algebraMap]
  fun_prop

end
end SPR.General.QuarticLift
