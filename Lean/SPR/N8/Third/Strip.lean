import SPR.General.PairingContacts
import SPR.N8.Third.Gap

/-!
# Squared contacts after removing an endpoint

Nonnegativity on the open ray extends to zero by continuity. After
removing a square the new quotient is still nonnegative and retains
the old leading coefficient. Its value at zero need not be positive.
-/

namespace SPR.N8.Third

open Polynomial SPR.General Set Filter

noncomputable section

/-- Properties preserved by stripping an interior double zero. -/
structure Sheet (S : ℝ[X]) (n : ℕ) : Prop where
  degree : S.natDegree ≤ n
  top : 0 < S.coeff n
  nonneg : ∀ t, 0 < t → 0 ≤ S.eval t

variable {S : ℝ[X]} {n : ℕ} {a b u v w : ℝ}

namespace Sheet

theorem zero (h : Sheet S n) : 0 ≤ S.eval 0 := by
  apply ge_of_tendsto (S.continuous.continuousWithinAt (x := 0) (s := Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.nonneg _ ht

theorem remove (h : Sheet S (n + 2)) (hu : 0 < u) (hz : S.eval u = 0) :
    ∃ L : ℝ[X], Sheet L n ∧ (∀ t, S.eval t = L.eval t * (t-u)^2) ∧
      ∀ t, u < t → S.eval t = 0 → L.eval t = 0 := by
  have hn (t : ℝ) (ht : 0 ≤ t) : 0 ≤ S.eval t := by
    rcases ht.eq_or_lt with rfl | ht
    · exact h.zero
    · exact h.nonneg _ ht
  obtain ⟨L,hL⟩ := sq_dvd_of_nonnegative_contact hu hn hz
  have he (t : ℝ) : S.eval t = L.eval t * (t-u)^2 := by
    rw [hL,eval_mul,eval_pow,eval_sub,eval_X,eval_C,mul_comm]
  have hl : L ≠ 0 := by
    intro e
    have ht := h.top
    simp [hL,e] at ht
  have hh : ((X-C u)^2).natDegree = 2 := by rw [natDegree_pow,natDegree_X_sub_C]
  have hd := h.degree
  rw [hL,natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero u)) hl,hh] at hd
  have hd' : L.natDegree ≤ n := by omega
  have hp := h.top
  have ht := ((monic_X_sub_C u).pow 2).coeff_natDegree
  rw [hh] at ht
  rw [hL,mul_comm,coeff_mul_add_eq_of_natDegree_le hd' hh.le,ht,mul_one] at hp
  have h₁ (t : ℝ) (ht : 0 < t) (htu : t ≠ u) : 0 ≤ L.eval t := by
    have hh' := h.nonneg t ht
    rw [he] at hh'
    exact nonneg_of_mul_nonneg_left hh' (sq_pos_of_ne_zero (sub_ne_zero.mpr htu))
  refine ⟨L,⟨hd',hp,?_⟩,he,?_⟩
  · intro t ht
    by_cases htu : t = u
    · subst t
      apply ge_of_tendsto (L.continuous.continuousWithinAt (x := u) (s := Ioi u))
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact h₁ x (hu.trans (show u < x from hx)) (ne_of_gt hx)
    · exact h₁ t ht htu
  · intro t ht hz'
    rw [he] at hz'
    exact (mul_eq_zero.mp hz').resolve_right (pow_ne_zero _ (sub_pos.mpr ht).ne')

/-- The two 22 contacts on the upper even end. -/
theorem upper (h : Sheet S 7) (ha : 0 < a) (hab : a < b) (za : S.eval a = 0)
    (zb : S.eval b = 0) : ∃ H : ℝ[X], Sheet H 3 ∧
      ∀ t, S.eval t = H.eval t * ((t-a)*(t-b))^2 := by
  obtain ⟨L,hL,eL,rL⟩ := remove (n := 5) h ha za
  obtain ⟨H,hH,eH,_⟩ := remove (n := 3) hL (ha.trans hab) (rL b hab zb)
  refine ⟨H,hH,fun t ↦ ?_⟩
  rw [eL,eH]
  ring

/-- Three contacts on the lower even end exhaust six degrees. -/
theorem lower (h : Sheet S 7) (hu : 0 < u) (huv : u < v) (hvw : v < w)
    (zu : S.eval u = 0) (zv : S.eval v = 0) (zw : S.eval w = 0) :
    ∃ m d : ℝ, 0 < m ∧ 0 ≤ d ∧ ∀ t, S.eval t = tail m d w t * ((t-u)*(t-v))^2 := by
  obtain ⟨L,hL,eL,rL⟩ := remove (n := 5) h hu zu
  obtain ⟨H,hH,eH,rH⟩ := remove (n := 3) hL (hu.trans huv) (rL v huv zv)
  obtain ⟨A,hA,eA,_⟩ := remove (n := 1) hH ((hu.trans huv).trans hvw)
    (rH w hvw (rL w (huv.trans hvw) zw))
  have he (t : ℝ) : A.eval t = A.coeff 1 * t + A.eval 0 := by
    rw [eval_eq_sum_range' (show A.natDegree < 2 from Nat.lt_succ_of_le hA.degree),
      ← coeff_zero_eq_eval_zero]
    simp [Finset.sum_range_succ,add_comm]
  refine ⟨_,_,hA.top,hA.zero,fun t ↦ ?_⟩
  rw [eL,eH,eA,he,tail]
  ring

end Sheet
end
end SPR.N8.Third
