import SPR.N9.Ratio.Product

/-!
# Removing any number of double contacts from a nonnegative spectrum

The quotient is nonnegative also at the removed roots. No hypothesis
on the exact multiplicities of the contacts is needed.
-/

namespace SPR.N9.Ratio

open Polynomial SPR.General.RadiusBound Set Filter
open scoped Topology

/-- Nonnegative spectrum of bounded degree on the closed half-line. -/
structure Sheet (p : ℝ[X]) (m : ℕ) : Prop where
  degree : p.natDegree ≤ m
  nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t

variable {p q : ℝ[X]} {k m : ℕ} {r : Fin k → ℝ} {x y : ℝ}

theorem extend_nonneg (p : ℝ[X]) (h : ∀ t : ℝ, 0 < t → 0 ≤ p.eval t) :
    ∀ t : ℝ, 0 ≤ t → 0 ≤ p.eval t := by
  have hh : closure (Ioi (0 : ℝ)) ⊆ {x | 0 ≤ p.eval x} :=
    closure_minimal (fun t ht ↦ h t ht) (isClosed_le continuous_const p.continuous)
  rw [closure_Ioi] at hh
  exact fun _ ht ↦ hh ht

theorem square_dvd (hs : Sheet p m) (hx : 0 < x) (he : p.eval x = 0) :
    (X - C x)^2 ∣ p := by
  have hmin : IsLocalMin (fun t ↦ p.eval t) x := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [he]
    exact hs.nonneg t (le_of_lt ht)
  have hd : p.derivative.eval x = 0 := hmin.hasDerivAt_eq_zero (p.hasDerivAt x)
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr he
  have hg' : g.eval x = 0 := by simpa [hg,derivative_mul] using hd
  obtain ⟨f,hf⟩ := dvd_iff_isRoot.mpr hg'
  exact ⟨f,by rw [hg,hf,pow_two,mul_assoc]⟩

theorem Sheet.divide_origin (hs : Sheet p (m + 1)) (hz : p.eval 0 = 0) :
    ∃ q : ℝ[X], p = X * q ∧ Sheet q m := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hz
  rw [map_zero,sub_zero] at hq
  refine ⟨q,hq,?_,extend_nonneg _ ?_⟩
  · by_cases hn : q = 0
    · simp [hn]
    have hd := hs.degree
    rw [hq,natDegree_mul X_ne_zero hn,natDegree_X] at hd
    omega
  · intro t ht
    have hh := hs.nonneg t ht.le
    rw [hq,eval_mul,eval_X] at hh
    exact nonneg_of_mul_nonneg_right hh ht

theorem Sheet.divide (hs : Sheet p (2 * k + m)) (hr : Function.Injective r)
    (hpos : ∀ i, 0 < r i) (hz : ∀ i, p.eval (r i) = 0) :
    ∃ q : ℝ[X], p = (nodeProduct r)^2 * q ∧ Sheet q m := by
  have hdv : (nodeProduct r)^2 ∣ p := by
    rw [nodeProduct,← Finset.prod_pow]
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hr.ne hij)).isUnit).pow
    exact fun i ↦ square_dvd hs (hpos i) (hz i)
  obtain ⟨q,hq⟩ := hdv
  have hn := (nodeProduct_monic r).ne_zero
  refine ⟨q,hq,?_,extend_nonneg _ ?_⟩
  · by_cases he : q = 0
    · simp [he]
    have hd := hs.degree
    rw [hq,natDegree_mul (pow_ne_zero _ hn) he,natDegree_pow,nodeProduct_degree,
      Fintype.card_fin] at hd
    omega
  · intro t ht
    by_contra! he
    apply hn
    apply eq_zero_of_infinite_isRoot
    apply infinite_of_mem_nhds t
    filter_upwards [Ioi_mem_nhds ht,q.continuous.continuousAt.eventually
      (gt_mem_nhds he)] with z hz' he'
    have hp := hs.nonneg z (le_of_lt hz')
    rw [hq,eval_mul,eval_pow] at hp
    by_contra hne
    exact (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hne) he').not_ge hp

end SPR.N9.Ratio

