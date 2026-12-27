import SPR.N9.Cofactors.Replace

/-!
# The polynomial sign criterion for synthesis

The leading four by four section supplies independence of the first nine
columns. In the other direction just expand the price of a strict numerator.
-/
namespace SPR.N9.StaticEnd.Grid
noncomputable section
open Polynomial Matrix SPR.General SPR.General.RadiusBound

variable {L : Grid} {G E O : ℝ[X]}

theorem test_zero (h : L.test G) : annihilates L.table (L.mass G) := by
  intro x
  have he (i : Fin 10) : (L.table *ᵥ x) i =
      L.a i * (fstPoly x).eval (L.t i) + L.b i * (sndPoly x).eval (L.t i) := by
    simpa only [recover_vector] using
      L.apply_blocks (E := fstPoly x) (O := sndPoly x) (blockPoly_degree _) (blockPoly_degree _) i
  simp_rw [he]
  exact balance (test_admits h) (blockPoly_degree _) (blockPoly_degree _)

theorem short_kernel (h : L.test G) (he : E.natDegree ≤ 4)
    (ho : O.natDegree ≤ 3)
    (hz : ∀ i, L.a i * E.eval (L.t i) + L.b i * O.eval (L.t i) = 0) :
    E = 0 ∧ O = 0 := by
  have ha (i : Fin 10) : L.a i ≠ 0 := by
    intro hh
    have hh' := h.2.2.2.1 i
    simp [mass, hh] at hh'
  have hz' : L.firstFour O := by
    intro k hk
    have hh := first_equation (G := (X : ℝ[X]) ^ k) (by rw [natDegree_X_pow]; omega) ha he
    rw [← neg_zero, ← hh, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have h₁ := ha i
    have h₂ := L.nz i
    rw [mass, mass]
    field_simp
    linear_combination (X ^ k : ℝ[X]).eval (L.t i) * hz i
  have hh := h.2.2.2.2 _ ho hz'
  refine ⟨?_,hh⟩
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ L.ordered.injective
  · intro i
    have hi := hz i
    rw [hh, eval_zero, mul_zero, add_zero] at hi
    rw [eval_zero]
    exact (mul_eq_zero.mp hi).resolve_left (ha i)
  rw [Fintype.card_fin, natDegree_zero]
  omega

theorem test_independent (h : L.test G) : independentNine L.table := by
  intro x hx hv
  have he : (fstPoly x).natDegree ≤ 4 := blockPoly_degree _
  have ho : (sndPoly x).natDegree ≤ 4 := blockPoly_degree _
  have hd : (sndPoly x).natDegree ≤ 3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    by_cases hn' : n = 4
    · rw [hn', ← last_coeff (fstPoly x), recover_vector, hx]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hz (i : Fin 10) :
      L.a i * (fstPoly x).eval (L.t i) + L.b i * (sndPoly x).eval (L.t i) = 0 := by
    rw [← L.apply_blocks he ho, recover_vector, hv]
    rfl
  obtain ⟨h₁,h₂⟩ := short_kernel h he hd hz
  have hl := recover_vector x
  rw [h₁,h₂] at hl
  rw [← hl]
  funext i
  refine Fin.addCases (m := 5) (n := 5) ?_ ?_ i <;> intro j <;>
    simp only [joinBlocks, Fin.addCases_left, Fin.addCases_right, coeff_zero, Pi.zero_apply]

-- Use the determinant identities without expanding the matrix entries.
attribute [local irreducible] table signedMinor Matrix.det

theorem test_rejects (h : L.test G) : ¬ L.oriented := by
  intro hs
  have hz := test_zero h
  have hp := h.2.2.2.1
  have hh := hs (same_orientation hz (test_independent h) hp)
  rw [hz.det (hp 0), mul_zero] at hh
  exact lt_irrefl _ hh

theorem expand_price (he : E.natDegree ≤ 4) (ho : O.natDegree ≤ 4)
    (hc : 0 < O.coeff 4)
    (ht : ∀ i, 0 < L.a i * E.eval (L.t i) + L.b i * O.eval (L.t i)) :
    L.oriented := by
  intro hm
  have hs := Finset.sum_pos (s := Finset.univ) (fun i _ => mul_pos (hm i) (ht i))
    Finset.univ_nonempty
  simp_rw [← L.apply_blocks he ho, mul_assoc] at hs
  rw [← Finset.mul_sum, last_expansion, last_coeff, ← mul_assoc] at hs
  exact pos_of_mul_pos_left hs hc.le

theorem oriented_of_synthesis (hs : L.M.box.HasSPR) : L.oriented := by
  obtain ⟨b,hd,h₀,h₉,hb⟩ := Box.exists_numerator_of_strictRows L.M.stable
    (Box.strictRows_of_hasSPR L.M.stable hs)
  have hh : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le hd.le
  have ho : (oddAxis b).natDegree ≤ 4 := oddAxis_degree_le hd.le
  have ht (i : Fin 10) := L.start.trans (L.ordered.monotone (Fin.zero_le i))
  cases hr : L.rev
  · apply expand_price hh ho
    · rw [coeff_oddAxis]
      norm_num
      exact h₉
    intro i
    rw [a, Grid.b, hr]
    exact direct_prices L.M h₀ hb _ _ (ht i)
  · apply expand_price (SPR.N8.View.ev_degree true ho) (SPR.N8.View.ev_degree true hh)
    · change 0 < ((evenAxis b).reflect 4).coeff 4
      rw [coeff_reflect, show revAt 4 4 = 0 by rfl, coeff_evenAxis]
      simpa using h₀
    intro i
    rw [a, Grid.b, hr]
    exact reverse_prices L.M hd h₉ hb _ _ (ht i)

/-- A criterion using only polynomial signs of the ten physical rows. -/
theorem oriented_criterion : SPR.General.P 9 ↔ ∀ L : Grid, L.oriented := by
  constructor
  · exact fun h L => oriented_of_synthesis (h L.M.box L.M.stable)
  intro h
  by_contra hf
  obtain ⟨L,G,hg⟩ := exact_test.mp hf
  exact test_rejects hg (h L)

end
end SPR.N9.StaticEnd.Grid
