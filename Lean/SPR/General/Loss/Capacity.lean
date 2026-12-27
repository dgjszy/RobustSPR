import SPR.General.Loss.TwoSources

/-!
# A single denominator has a limited number of positive contacts

For each missing end of the weak numerator one degree is reserved
in the compact spectrum. The quotient by the interior squares still
vanishes at precisely those endpoints at which the spectrum vanishes.
-/

namespace SPR.General.Loss

open Polynomial Set

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {K : Box n} {a b p : ℝ[X]}

def marked (x : ι → ℝ) : ℝ[X] := ∏ i, (X - C (x i)) ^ 2

theorem marked_degree (x : ι → ℝ) : (marked x).natDegree = 2 * Fintype.card ι := by
  rw [marked,natDegree_prod_of_monic (s := Finset.univ) (f := fun i ↦ (X - C (x i)) ^ 2)
    (fun i _ ↦ (monic_X_sub_C (x i)).pow 2)]
  simp [natDegree_pow,mul_comm]

theorem marked_dvd {x : ι → ℝ} (hx : Function.Injective x)
    (h : ∀ i, (X - C (x i)) ^ 2 ∣ p) : marked x ∣ p := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hx.ne hij)).isUnit).pow
  · exact fun i _ ↦ h i

theorem marked_off {x : ι → ℝ} {y : ℝ} (h : ∀ i, y ≠ x i) : (marked x).eval y ≠ 0 := by
  simp only [marked,eval_prod,eval_pow,eval_sub,eval_X,eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (sub_ne_zero.mpr (h i))

private theorem end_cost (hp : p ≠ 0) {e t : Bool} (h₀ : e → p.eval 0 = 0)
    (h₁ : t → p.eval 1 = 0) : e.toNat + t.toNat ≤ p.natDegree := by
  have low (he : e) := dvd_iff_isRoot.mpr (h₀ he)
  have high (ht : t) := dvd_iff_isRoot.mpr (h₁ ht)
  cases e <;> cases t
  · exact Nat.zero_le _
  · have hh := natDegree_le_of_dvd (high rfl) hp
    rw [natDegree_X_sub_C] at hh
    exact hh
  · simpa using natDegree_le_of_dvd (low rfl) hp
  · have hc := isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (zero_ne_one : (0 : ℝ) ≠ 1)).isUnit
    have hd := natDegree_le_of_dvd (hc.mul_dvd (low rfl) (high rfl)) hp
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
      natDegree_X_sub_C,natDegree_X_sub_C] at hd
    exact hd

/-- The same bound works for an arbitrary finite selection, including the empty one. -/
theorem contact_capacity {x : ι → ℝ} (hp : p ≠ 0) (hx : Function.Injective x)
    (hi : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (hm : ∀ i, (X - C (x i)) ^ 2 ∣ p)
    {e t : Bool} (h₀ : e → p.eval 0 = 0) (h₁ : t → p.eval 1 = 0) :
    2 * Fintype.card ι + e.toNat + t.toNat ≤ p.natDegree := by
  obtain ⟨q,hq⟩ := marked_dvd hx hm
  rw [hq] at hp h₀ h₁ ⊢
  have hq' := right_ne_zero_of_mul hp
  have hc : e.toNat + t.toNat ≤ q.natDegree := by
    apply end_cost hq'
    · intro he
      have heq := h₀ he
      rw [eval_mul] at heq
      exact (mul_eq_zero.mp heq).resolve_left (marked_off (fun i ↦ (hi i).1.ne))
    · intro ht
      have heq := h₁ ht
      rw [eval_mul] at heq
      exact (mul_eq_zero.mp heq).resolve_left (marked_off (fun i ↦ (hi i).2.ne'))
  rw [natDegree_mul (left_ne_zero_of_mul hp) hq',marked_degree,add_assoc]
  exact Nat.add_le_add_left hc _

theorem Reference.capacity (h : Reference K b) (ha : K.Contains a)
    {x : ι → ℝ} (hx : Function.Injective x) (hi : ∀ i, x i ∈ Ioo (0 : ℝ) 1)
    (hz : ∀ i, (spectrum n a b).eval (x i) = 0)
    {e t : Bool} (h₀ : e → b.coeff 0 = 0) (h₁ : t → b.coeff n = 0) :
    2 * Fintype.card ι + e.toNat + t.toNat ≤ n := by
  refine le_trans (contact_capacity (h.spectrum_ne ha) hx hi
    (fun i ↦ interior_square (fun _ ↦ h.nonnegative ha) (hi i) (hz i)) ?_ ?_)
    (spectrum_degree _ _ _)
  · intro he
    exact (h.atZero ha (h₀ he)).tight h
  · intro ht
    exact (h.atOne ha (h₁ ht)).tight h

end
end SPR.General.Loss

