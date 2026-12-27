import SPR.General.Split.Blocking
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Separation of the strict design problem

The output of the design consists of the negatives of the separator
margins and the column sums. A functional bounded above on the open
negative orthant is nonnegative on each coordinate. No closure of the
set of possible designs is needed.
-/

namespace SPR.General.Split

open Set

noncomputable section

section Functional

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem coordinates (f : StrongDual ℝ (ι → ℝ)) (r : ι → ℝ) :
    f r = ∑ i, f (Pi.single i 1) * r i := by
  have hr : r = ∑ i, r i • Pi.single i (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hr]
  simp [mul_comm]

omit [DecidableEq ι] in
/-- A convex set containing zero misses the open negative orthant
only if some nonzero nonnegative linear price is nonnegative on it. -/
theorem separate {s : Set (ι → ℝ)} (hs : Convex ℝ s) (hz : 0 ∈ s)
    (h : ¬ ∃ v ∈ s, ∀ i, v i < 0) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (∃ i, 0 < d i) ∧ ∀ v ∈ s, 0 ≤ ∑ i, d i * v i := by
  classical
  let N : Set (ι → ℝ) := {v | ∀ i, v i < 0}
  have hc : Convex ℝ N := by
    intro x hx y hy a b ha hb he i
    exact convex_Iio (0 : ℝ) (hx i) (hy i) ha hb he
  have ho : IsOpen N := by
    simp only [N, setOf_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i) continuous_const
  have hd : Disjoint N s := disjoint_left.mpr fun v hv hv' ↦ h ⟨v, hv', hv⟩
  obtain ⟨f, u, hl, hr⟩ := geometric_hahn_banach_open hc ho hs hd
  let x : ι → ℝ := fun _ ↦ -1
  have hx : x ∈ N := fun _ ↦ neg_one_lt_zero
  have hu : 0 ≤ u := by
    by_contra! hu
    have hv := hl x hx
    let t := u / f x
    have ht : 0 < t := div_pos_of_neg_of_neg hu (hv.trans hu)
    have hb := hl (t • x) (fun i ↦ mul_neg_of_pos_of_neg ht (hx i))
    rw [map_smul, smul_eq_mul, show t * f x = u from div_mul_cancel₀ _ (hv.trans hu).ne] at hb
    exact lt_irrefl _ hb
  have hu0 : u = 0 := le_antisymm (by simpa using hr _ hz) hu
  subst u
  let d : ι → ℝ := fun i ↦ f (Pi.single i 1)
  have hn (i) : 0 ≤ d i := by
    by_contra! hi
    let t := f x / d i
    have ht : 0 < t := div_pos_of_neg_of_neg (hl x hx) hi
    have hn' : x - t • Pi.single i 1 ∈ N := by
      intro j
      apply lt_of_le_of_lt _ (hx j)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_le_self_iff, Pi.single_apply]
      split <;> positivity
    have ht' := hl _ hn'
    rw [map_sub, map_smul, smul_eq_mul, show t * f (Pi.single i 1) = f x from
      div_mul_cancel₀ _ hi.ne, sub_self] at ht'
    exact lt_irrefl _ ht'
  refine ⟨d, hn, ?_, fun v hv ↦ ?_⟩
  · by_contra! he
    have hz' : f x = 0 := by
      rw [coordinates]
      apply Finset.sum_eq_zero
      exact fun i _ ↦ mul_eq_zero_of_left (le_antisymm (he i) (hn i)) _
    exact (hl x hx).ne hz'
  · rw [show (∑ i, d i * v i) = f v from (coordinates _ _).symm]
    exact hr v hv

end Functional

variable {h r m : ℕ} (G : Grid ℝ h r) (p : ℕ)

/-- Before testing the signs, allow zero lower endpoints and widths. -/
def Allowed (S : Set (Fin m)) (X : Axis ℝ m) (y : Fin r → ℝ) : Prop :=
  (∀ j, 0 ≤ X.lo j) ∧ (∀ j, 0 ≤ X.w j) ∧ (∀ j ∉ S, X.w j = 0) ∧ InBands G X y

/-- Negative outputs mean strict feasibility of both systems of inequalities. -/
def out (X : Axis ℝ m) (y : Fin r → ℝ) : Fin h ⊕ Fin m → ℝ :=
  Sum.elim (fun a ↦ -gap G p X a) (column G p y)

/-- All linear outputs at the allowed positions. -/
def outputs (S : Set (Fin m)) : Set (Fin h ⊕ Fin m → ℝ) :=
  {v | ∃ X y, Allowed G S X y ∧ v = out G p X y}

variable {S : Set (Fin m)} {X Y : Axis ℝ m} {y z : Fin r → ℝ} {a b : ℝ}

/-- Add two scaled designs before any strictness condition is imposed. -/
def blend (a b : ℝ) (X Y : Axis ℝ m) : Axis ℝ m :=
  ⟨a • X.lo + b • Y.lo, a • X.w + b • Y.w⟩

theorem blend_value (u : ℝ) :
    (blend a b X Y).value u = a * X.value u + b * Y.value u := by
  simp only [Axis.value, blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem blend_radius (u : ℝ) :
    (blend a b X Y).radius u = a * X.radius u + b * Y.radius u := by
  simp only [Axis.radius, blend, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    add_mul, mul_assoc, Finset.sum_add_distrib]

theorem Allowed.blend (hx : Allowed G S X y) (hy : Allowed G S Y z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Allowed G S (Split.blend a b X Y) (a • y + b • z) := by
  obtain ⟨hxl, hxw, hxz, hx⟩ := hx
  obtain ⟨hyl, hyw, hyz, hy⟩ := hy
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hxl j)) (mul_nonneg hb (hyl j)),
    fun j ↦ add_nonneg (mul_nonneg ha (hxw j)) (mul_nonneg hb (hyw j)), ?_, ?_⟩
  · intro j hj
    simp [Split.blend, hxz j hj, hyz j hj]
  · intro i
    rw [blend_value, blend_radius, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, add_sub_add_comm, ← mul_sub, ← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)

theorem blend_out :
    out G p (blend a b X Y) (a • y + b • z) = a • out G p X y + b • out G p Y z := by
  funext k
  cases k with
  | inl u =>
    simp only [out, Sum.elim_inl, gap, blend_value, blend_radius, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  | inr j =>
    simp only [out, Sum.elim_inr, column, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    ring

theorem zero_outputs : 0 ∈ outputs G p S := by
  refine ⟨⟨0, 0⟩, 0, ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ rfl, ?_⟩, ?_⟩
  · simp [InBands, Axis.value, Axis.radius]
  · funext k
    cases k <;> simp [out, gap, Axis.value, Axis.radius, column]

theorem convex_outputs : Convex ℝ (outputs G p S) := by
  rintro _ ⟨X, y, hx, rfl⟩ _ ⟨Y, z, hy, rfl⟩ a b ha hb _
  exact ⟨_, _, hx.blend G hy ha hb, (blend_out _ _).symm⟩

end

end SPR.General.Split
