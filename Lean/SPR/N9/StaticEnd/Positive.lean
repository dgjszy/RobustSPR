import SPR.N9.StaticEnd.Solve

/-!
# One-sided test using the actual endpoint signs

A strict numerator paired with positive masses gives a strictly positive
last moment. Its multiplier is the top numerator coefficient in the
direct chart and the constant coefficient in the reverse chart.
-/
namespace SPR.N9.StaticEnd.Grid
noncomputable section
open Polynomial SPR.General SPR.General.RadiusBound
variable {L : Grid} {G E O : ℝ[X]}

theorem positive_last (hg : G.natDegree ≤ 4) (hp : ∀ i, 0 < L.mass G i)
    (hz : L.firstFour G) (he : E.natDegree ≤ 4) (ho : O.natDegree ≤ 4)
    (hc : 0 < O.coeff 4)
    (ht : ∀ i, 0 < L.a i * E.eval (L.t i) + L.b i * O.eval (L.t i)) :
    0 < L.form G (X ^ 4) := by
  have ha (i : Fin 10) : L.a i ≠ 0 := by
    intro hh
    have h := hp i
    simp [mass, hh] at h
  have hs := Finset.sum_pos (s := Finset.univ) (fun i _ => mul_pos (hp i) (ht i))
    Finset.univ_nonempty
  simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib] at hs
  rw [first_equation hg ha he, zero_add] at hs
  change 0 < L.form G O at hs
  rw [fourth hz (ho.antisymm (le_natDegree_of_ne_zero hc.ne'))] at hs
  exact pos_of_mul_pos_right hs hc.le

theorem physical_last (hs : L.M.box.HasSPR) (hg : G.natDegree ≤ 4)
    (hp : ∀ i, 0 < L.mass G i) (hz : L.firstFour G) :
    0 < L.form G (X ^ 4) := by
  obtain ⟨b,hd,h₀,h₉,hb⟩ := Box.exists_numerator_of_strictRows L.M.stable
    (Box.strictRows_of_hasSPR L.M.stable hs)
  have hh : (evenAxis b).natDegree ≤ 4 := evenAxis_degree_le hd.le
  have ho : (oddAxis b).natDegree ≤ 4 := oddAxis_degree_le hd.le
  have ht (i : Fin 10) := L.start.trans (L.ordered.monotone (Fin.zero_le i))
  cases hr : L.rev
  · apply positive_last hg hp hz hh ho
    · rw [coeff_oddAxis]
      norm_num
      exact h₉
    intro i
    rw [a, Grid.b, hr]
    exact direct_prices L.M h₀ hb _ _ (ht i)
  · apply positive_last hg hp hz (SPR.N8.View.ev_degree true ho) (SPR.N8.View.ev_degree true hh)
    · change 0 < ((evenAxis b).reflect 4).coeff 4
      rw [coeff_reflect, show revAt 4 4 = 0 by rfl, coeff_evenAxis]
      simpa using h₀
    intro i
    rw [a, Grid.b, hr]
    exact reverse_prices L.M hd h₉ hb _ _ (ht i)

/-- Neither an unknown polynomial nor a determinant side condition
is required in the universal implication. -/
def positive (L : Grid) : Prop :=
  (∀ i, 0 < L.mass L.candidate 0 * L.mass L.candidate i) →
    0 < L.mass L.candidate 0 * L.form L.candidate (X ^ 4)

theorem of_synthesis (hs : L.M.box.HasSPR) : L.positive := by
  intro hp
  rw [← form_mul]
  apply physical_last hs ((natDegree_C_mul_le _ _).trans L.candidate_deg)
  · intro i
    rw [mass_mul]
    exact hp i
  intro k hk
  rw [form_mul, L.candidate_rows k hk, mul_zero]

theorem positive_criterion : SPR.General.P 9 ↔ ∀ L : Grid, L.positive := by
  constructor
  · exact fun h L => of_synthesis (h L.M.box L.M.stable)
  intro h
  by_contra hf
  obtain ⟨L,he⟩ := determinant_criterion.mp hf
  have hh := h L he.2.2
  rw [he.2.1, mul_zero] at hh
  exact (lt_irrefl _) hh

end
end SPR.N9.StaticEnd.Grid
