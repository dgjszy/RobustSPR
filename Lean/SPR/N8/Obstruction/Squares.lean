import SPR.N8.Obstruction.Ray

/-!
# Simultaneous deflation at the prescribed positive contacts

Divide out all selected double roots of a nonnegative corner polynomial.
Continuity at the divided root handles extra multiplicity. The remaining
polynomial retains a finite nonnegativity certificate on its smaller degree
budget. No assumptions on other roots are used.
-/

namespace SPR.N8

open Polynomial Filter Set SPR.General
open scoped Topology

noncomputable section

variable {ι : Type} {x : ι → ℝ} {p : ℝ[X]}

/-- Product of the prescribed contact squares for one corner. -/
def contactSquares (x : ι → ℝ) (s : Finset ι) :=
  ∏ i ∈ s, (X - C (x i))^2

theorem squares_monic (x : ι → ℝ) (s : Finset ι) : (contactSquares x s).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ (monic_X_sub_C (x i)).pow _

theorem squares_degree (x : ι → ℝ) (s : Finset ι) :
    (contactSquares x s).natDegree = 2*s.card := by
  unfold contactSquares
  rw [natDegree_prod_of_monic _ _ (fun i _ ↦ (monic_X_sub_C _).pow 2)]
  simp [natDegree_pow,mul_comm]

private theorem remove_one (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t) {r : ℝ}
    (hr : 0 < r) (hz : p.eval r = 0) :
    ∃ q, p = (X-C r)^2 * q ∧ ∀ t : ℝ, 0 ≤ t → 0 ≤ q.eval t := by
  obtain ⟨q,hq⟩ := sq_dvd_of_nonnegative_contact hr hp hz
  have h (t : ℝ) (ht : 0 ≤ t) (hn : t ≠ r) : 0 ≤ q.eval t := by
    have hv := hp t ht
    rw [hq,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hv
    exact nonneg_of_mul_nonneg_right hv (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  refine ⟨q,hq,fun t ht ↦ ?_⟩
  rcases eq_or_ne t r with he | he
  · subst t
    apply ge_of_tendsto (q.continuous.continuousWithinAt (s := Ioi r) (x := r)).tendsto
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact h y (hr.trans hy).le (ne_of_gt hy)
  · exact h t ht he

private theorem deflate_all (hx : Function.Injective x) (s : Finset ι)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t)
    (hz : ∀ i ∈ s, 0 < x i ∧ p.eval (x i) = 0) :
    ∃ q, p = contactSquares x s * q ∧ ∀ t : ℝ, 0 ≤ t → 0 ≤ q.eval t := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨p,by simp [contactSquares],hp⟩
  | @insert i s hi ih =>
    obtain ⟨hr,he⟩ := hz i (Finset.mem_insert_self ..)
    obtain ⟨r,hr',hn⟩ := remove_one hp hr he
    have h (j) (hj : j ∈ s) : 0 < x j ∧ r.eval (x j) = 0 := by
      obtain ⟨hp',hv⟩ := hz j (Finset.mem_insert_of_mem hj)
      have hne : x j ≠ x i := hx.ne (fun e ↦ hi (e ▸ hj))
      rw [hr',eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hv
      exact ⟨hp',(mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne))⟩
    obtain ⟨q,hq,hw⟩ := ih hn h
    refine ⟨q,?_,hw⟩
    rw [hr',hq,contactSquares,contactSquares,Finset.prod_insert hi,mul_assoc]

/-- Exact degree cost of the selected contacts, including an extra-degree
drop of the actual polynomial when its nominal leading coefficient vanishes. -/
theorem deflate_contacts (hx : Function.Injective x) (s : Finset ι)
    (hp : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t) (hn : p ≠ 0)
    (hz : ∀ i ∈ s, 0 < x i ∧ p.eval (x i) = 0) :
    ∃ q, p = contactSquares x s * q ∧
      2*s.card + q.natDegree = p.natDegree ∧ Ray q.natDegree q := by
  obtain ⟨q,hq,hw⟩ := deflate_all hx s hp hz
  have hne : q ≠ 0 := by intro he; simp only [he,mul_zero] at hq; exact hn hq
  refine ⟨q,hq,?_,Ray.of_nonneg le_rfl hw⟩
  rw [hq,natDegree_mul (squares_monic _ _).ne_zero hne,squares_degree]

end
end SPR.N8
