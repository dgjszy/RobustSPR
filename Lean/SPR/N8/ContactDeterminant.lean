import SPR.General.ParityCoprime
import SPR.N8.WeakReference

/-!
# Eighth-order scalar contact polynomial

The determinant of the two numerator axes sends the full space of
degree-at-most-eight numerators onto polynomials of degree at most seven.
Its constant and degree-seven coefficients represent the two physical
end rows whenever those endpoints are contacts.
-/

namespace SPR.N8

open Polynomial SPR.General SPR.General.RadiusBound

noncomputable section

/-- The scalar polynomial that pairs every test numerator with the
contact height of the same weak reference. -/
def contactDeterminant (b f : ℝ[X]) : ℝ[X] :=
  evenAxis b * oddAxis f - oddAxis b * evenAxis f

/-- The determinant on the complete numerator coefficient space has degree at most seven. -/
theorem contactDeterminant_degree_le {b f : ℝ[X]} (hb : b.natDegree ≤ 8)
    (hf : f.natDegree ≤ 8) : (contactDeterminant b f).natDegree ≤ 7 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le
    ((natDegree_mul_le ..).trans (add_le_add (evenAxis_degree_le hb) (oddAxis_degree_le hf)))
    ((natDegree_mul_le ..).trans (add_le_add (oddAxis_degree_le hb) (evenAxis_degree_le hf)))

/-- The constant coordinate represents a zero-frequency contact. -/
theorem contactDeterminant_coeff_zero (b f : ℝ[X]) :
    (contactDeterminant b f).coeff 0 = b.coeff 0 * f.coeff 1 - b.coeff 1 * f.coeff 0 := by
  simp [contactDeterminant, coeff_evenAxis, coeff_oddAxis]

/-- The highest coordinate represents an infinite-frequency contact. -/
theorem contactDeterminant_coeff_seven {b f : ℝ[X]} (hb : b.natDegree ≤ 8)
    (hf : f.natDegree ≤ 8) :
    (contactDeterminant b f).coeff 7 = b.coeff 7 * f.coeff 8 - b.coeff 8 * f.coeff 7 := by
  have h₁ := coeff_mul_add_eq_of_natDegree_le (evenAxis_degree_le hb) (oddAxis_degree_le hf)
  have h₂ := coeff_mul_add_eq_of_natDegree_le (oddAxis_degree_le hb) (evenAxis_degree_le hf)
  change (_ * _ : ℝ[X]).coeff 7 = (evenAxis b).coeff 4 * (oddAxis f).coeff 3 at h₁
  change (_ * _ : ℝ[X]).coeff 7 = (oddAxis b).coeff 3 * (evenAxis f).coeff 4 at h₂
  rw [contactDeterminant, coeff_sub, h₁, h₂]
  norm_num [coeff_evenAxis, coeff_oddAxis]
  ring

/-- Reduce the odd test block modulo the cubic reference block. The remaining
even test block has degree at most four by the determinant equation. -/
theorem exists_bounded_determinant_solution {F G H : ℝ[X]} (hc : IsCoprime F G)
    (hF : F.natDegree ≤ 4) (hG : G.natDegree = 3) (hH : H.natDegree ≤ 7) :
    ∃ E O : ℝ[X], E.natDegree ≤ 4 ∧ O.natDegree ≤ 3 ∧ F * O - G * E = H := by
  obtain ⟨v, u, hbez⟩ := hc
  let O := (v * H) % G
  let Q := (v * H) / G
  let E := -(u * H + F * Q)
  have hr : O + G * Q = v * H := EuclideanDomain.mod_add_div (v * H) G
  have hO : O.natDegree < 3 := by
    have hn := natDegree_mod_lt (v * H) (show G.natDegree ≠ 0 by omega)
    rwa [hG] at hn
  have heq : F * O - G * E = H := by
    calc
      F * O - G * E = F * (O + G * Q) + G * (u * H) := by dsimp [E]; ring
      _ = (v * F + u * G) * H := by rw [hr]; ring
      _ = H := by rw [hbez, one_mul]
  have hG₀ : G ≠ 0 := by
    intro hg
    simp [hg] at hG
  have hE : E.natDegree ≤ 4 := by
    by_cases he : E = 0
    · simp [he]
    have hle : (F * O - H).natDegree ≤ 7 :=
      (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le ..).trans (by omega)) hH)
    have hrew : F * O - H = G * E := by rw [← heq]; ring
    rw [hrew, natDegree_mul hG₀ he, hG] at hle
    omega
  exact ⟨E, O, hE, hO.le, heq⟩

/-- Every scalar test of degree at most seven lifts to a numerator of degree at most eight. -/
theorem exists_contactDeterminant_eq {b H : ℝ[X]}
    (hc : IsCoprime (evenAxis b) (oddAxis b)) (hb : b.natDegree ≤ 8)
    (hb₇ : b.coeff 7 ≠ 0) (hH : H.natDegree ≤ 7) :
    ∃ f : ℝ[X], f.natDegree ≤ 8 ∧ contactDeterminant b f = H := by
  have hG : (oddAxis b).natDegree = 3 := by
    apply (oddAxis_degree_le hb).antisymm
    apply le_natDegree_of_ne_zero
    rw [coeff_oddAxis]
    norm_num [hb₇]
  obtain ⟨E, O, hE, hO, heq⟩ :=
    exists_bounded_determinant_solution hc (evenAxis_degree_le hb) hG hH
  exact ⟨assemble E O, degree_assemble_le_eight hE hO, by
    rwa [contactDeterminant, evenAxis_assemble', oddAxis_assemble']⟩

private theorem weak_factor_seven_one_pos {b d : ℝ[X]} {e : ℕ}
    (he : e ≤ 1) (hb : b = X ^ e * d) (hd : IsHurwitz d)
    (h₇ : 7 ≤ b.natDegree) (hpos : 0 < b.leadingCoeff) :
    0 < b.coeff 7 ∧ 0 < b.coeff 1 := by
  have hd₀ : d ≠ 0 := by
    intro h
    simp [hb, h] at hpos
  have hddeg : b.natDegree = e + d.natDegree := by
    rw [hb, natDegree_mul (pow_ne_zero _ X_ne_zero) hd₀, natDegree_X_pow]
  have hdpos : 0 < d.leadingCoeff := by
    simpa [hb, leadingCoeff_mul, leadingCoeff_pow] using hpos
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · rw [pow_zero, one_mul] at hb
    exact ⟨hb ▸ Hurwitz.hurwitz_coeff_pos hd hdpos 7 (hb ▸ h₇),
      hb ▸ Hurwitz.hurwitz_coeff_pos hd hdpos 1 (by omega)⟩
  · rw [hb, pow_one]
    change 0 < (X * d).coeff (6 + 1) ∧ 0 < (X * d).coeff (0 + 1)
    rw [coeff_X_mul, coeff_X_mul]
    exact ⟨Hurwitz.hurwitz_coeff_pos hd hdpos 6 (by omega),
      Hurwitz.hurwitz_coeff_pos hd hdpos 0 (Nat.zero_le _)⟩

/-- The actual weak reference has positive degree-seven and degree-one coefficients. -/
theorem weakReference_coeff_seven_one_pos {K : Box 8} (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) :
    let b := numeratorPoly D.weak
    0 < b.coeff 7 ∧ 0 < b.coeff 1 := by
  obtain ⟨_, hdeg, hpos, _, _⟩ := weakReference_properties hs D
  obtain ⟨e, d, he, hb, hd⟩ := weakReference_factor hs hf D
  exact weak_factor_seven_one_pos he hb hd (by omega) hpos

/-- For a failed stable box, the actual weak reference permits all
scalar contact tests of degree at most seven. -/
theorem exists_weakReference_contactDeterminant_eq {K : Box 8} (hs : K.Stable)
    (hf : ¬ K.HasSPR) (D : K.ContactCertificate) {H : ℝ[X]} (hH : H.natDegree ≤ 7) :
    ∃ f : ℝ[X], f.natDegree ≤ 8 ∧ contactDeterminant (numeratorPoly D.weak) f = H := by
  obtain ⟨e, d, he, hb, hd⟩ := weakReference_factor hs hf D
  exact exists_contactDeterminant_eq (isCoprime_axes_of_hurwitz_factor he hb hd)
    (natDegree_numeratorPoly_le _) (weakReference_coeff_seven_one_pos hs hf D).1.ne' hH

end

end SPR.N8
