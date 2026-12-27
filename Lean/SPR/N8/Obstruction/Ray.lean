import SPR.General.PairingContacts
import Mathlib.Analysis.Polynomial.Basic

/-!
# A finite algebraic test for a nonnegative corner spectrum

A nonconstant polynomial nonnegative on the nonnegative ray attains
a minimum there. Subtract it and divide out either the endpoint or the
square at a positive minimizer. Repeating this at most eight times uses
only nonnegative constants and polynomial identities. No root isolation
or multiplicity bound beyond the lower bound two is required.
-/

namespace SPR.N8

open Polynomial Filter Set SPR.General
open scoped Topology

noncomputable section

/-- A finite expression with at most n successive nonconstant factors.
A square factor is evaluated at a real parameter, including repeated roots. -/
def Ray : ℕ → ℝ[X] → Prop
  | 0, p => ∃ m : ℝ, 0 ≤ m ∧ p = C m
  | n + 1, p => ∃ m : ℝ, 0 ≤ m ∧ ∃ q : ℝ[X], q.natDegree ≤ n ∧ Ray n q ∧
      (p = C m + X * q ∨ ∃ r : ℝ, 0 < r ∧ p = C m + (X - C r)^2 * q)

namespace Ray

variable {p : ℝ[X]} {n : ℕ}

theorem nonneg (h : Ray n p) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ p.eval t := by
  induction n generalizing p with
  | zero =>
    obtain ⟨m,hm,rfl⟩ := h
    simpa using hm
  | succ n ih =>
    obtain ⟨m,hm,q,_,hq,hf⟩ := h
    have hv := ih hq
    rcases hf with rfl | ⟨r,_,rfl⟩
    · simpa only [eval_add,eval_C,eval_mul,eval_X] using add_nonneg hm (mul_nonneg ht hv)
    · rw [eval_add,eval_C,eval_mul,eval_pow]
      exact add_nonneg hm (mul_nonneg (sq_nonneg _) hv)

private theorem minimum (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ t : ℝ, 0 ≤ t → p.eval r ≤ p.eval t := by
  by_cases hd : p.natDegree = 0
  · exact ⟨0,le_rfl,fun t _ ↦ by rw [eq_C_of_natDegree_eq_zero hd]; simp⟩
  have hg := p.abs_tendsto_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd))
  obtain ⟨a,ha⟩ := eventually_atTop.1 (hg.eventually_gt_atTop (p.eval 0))
  let b := max a 0
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl,le_max_right _ _⟩
  obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,h0⟩ p.continuous.continuousOn
  refine ⟨r,hr.1,fun t ht ↦ ?_⟩
  rcases le_total t b with h | h
  · exact hmin ⟨ht,h⟩
  · have hh := ha t ((le_max_left a 0).trans h)
    rw [abs_of_nonneg (hp t ht)] at hh
    exact (hmin h0).trans hh.le

/-- Recover a quotient also at the divided root by continuity from the right. -/
private theorem fill (q : ℝ[X]) (r : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≠ r → 0 ≤ q.eval t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ q.eval t := by
  intro t ht
  by_cases he : t = r
  · subst t
    apply ge_of_tendsto (q.continuous.continuousWithinAt (s := Ioi r) (x := r)).tendsto
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h y (ht.trans (le_of_lt hy)) (ne_of_gt hy)
  · exact h t ht he

private theorem deflate (hd : p.natDegree ≤ n + 1)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t) {r : ℝ} (hr : 0 ≤ r) (hz : p.eval r = 0) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ (∀ t : ℝ, 0 ≤ t → 0 ≤ q.eval t) ∧
      (p = X * q ∨ ∃ a : ℝ, 0 < a ∧ p = (X - C a)^2 * q) := by
  rcases hr.eq_or_lt with he | ht
  · subst r
    obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
    rw [map_zero,sub_zero] at hq
    refine ⟨q,?_,fill q 0 ?_,Or.inl hq⟩
    · by_cases h : q = 0
      · simp [h]
      rw [hq,natDegree_mul X_ne_zero h,natDegree_X] at hd
      omega
    · intro t h hn
      have hh := hp t h
      rw [hq,eval_mul,eval_X] at hh
      exact nonneg_of_mul_nonneg_right hh (h.lt_of_ne hn.symm)
  · obtain ⟨q,hq⟩ := sq_dvd_of_nonnegative_contact ht hp hz
    refine ⟨q,?_,fill q r ?_,Or.inr ⟨r,ht,hq⟩⟩
    · by_cases h : q = 0
      · simp [h]
      rw [hq,natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero _)) h,
        natDegree_pow,natDegree_X_sub_C] at hd
      omega
    · intro t h hn
      have hh := hp t h
      rw [hq,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hh
      exact nonneg_of_mul_nonneg_right hh (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))

/-- Completeness has no strict positivity or simple-root hypothesis. -/
theorem of_nonneg (hd : p.natDegree ≤ n) (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t) :
    Ray n p := by
  induction n generalizing p with
  | zero =>
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    exact ⟨_,by simpa only [coeff_zero_eq_eval_zero] using hp 0 le_rfl,he⟩
  | succ n ih =>
    obtain ⟨r,hr,hm⟩ := minimum hp
    let f := p - C (p.eval r)
    have hf : f.natDegree ≤ n + 1 := (natDegree_sub_le ..).trans (max_le hd (by simp))
    have hv (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f.eval t := by
      simp only [f,eval_sub,eval_C]
      exact sub_nonneg.mpr (hm t ht)
    obtain ⟨q,hq,hh,hj⟩ := deflate hf hv hr (by simp [f])
    refine ⟨p.eval r,hp _ hr,q,hq,ih hq hh,?_⟩
    rcases hj with h | ⟨a,ha,h⟩
    · exact Or.inl (sub_eq_iff_eq_add'.mp h)
    · exact Or.inr ⟨a,ha,sub_eq_iff_eq_add'.mp h⟩

end Ray
end
end SPR.N8
