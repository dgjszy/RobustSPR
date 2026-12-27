import SPR.General.Regular.Tests
import SPR.General.Loss.Row

/-!
# Determinants for a weak direction of a raw box

No higher direction is assumed. The weak numerator may have one root at
the origin or degree one below the carrier. In both cases its coefficient
at n-1 is nonzero and its two axes are coprime.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Regular RadiusBound

noncomputable section

variable {n : ℕ} {K : RawBox n} {b f : ℝ[X]}

/-- Coefficients in the ambient order, including both endpoints. -/
def vec (n : ℕ) (f : ℝ[X]) : RowSpace n := fun i ↦ f.coeff i

@[simp] theorem from_vec (hd : f.natDegree ≤ n) : numeratorPoly (vec n f) = f :=
  numeratorPoly_eq_of_degree hd

theorem one_pos_of_zero (H : Weak K b) (hz : b.coeff 0 = 0) : 0 < b.coeff 1 := by
  have hd := H.flip.degree
  have hh : (reflect n b).natDegree ≠ n := by
    intro he
    have hp := H.flip.lead.1
    rw [leadingCoeff, he, coeff_reflect, revAt_le le_rfl, Nat.sub_self, hz] at hp
    exact lt_irrefl _ hp
  have hn := H.order
  have ht := H.flip.lead.2
  have he : (reflect n b).natDegree = n - 1 := by omega
  have hp := H.flip.lead.1
  rwa [leadingCoeff, he, coeff_reflect, revAt_le (Nat.sub_le n 1),
    show n - (n - 1) = 1 by omega] at hp

theorem factor (H : Weak K b) :
    ∃ e : ℕ, ∃ d : ℝ[X], e ≤ 1 ∧ b = X ^ e * d ∧ IsHurwitz d := by
  rcases (Witness.weak_coefficients H.stable H.degree H.pair 0).eq_or_lt with hb | hb
  · have he : b = X * b.divX := by simpa [← hb] using (X_mul_divX_add b).symm
    refine ⟨1, b.divX, le_rfl, by rw [pow_one]; exact he, ?_⟩
    intro z hz
    have hv : Segment.value b.divX z = 0 := by
      simpa [IsRoot, Segment.value, eval_map] using hz
    have hz' : z ≠ 0 := by
      intro h
      rw [h] at hv
      have h1 : b.coeff 1 = 0 := by simpa [Segment.value, coeff_divX] using hv
      exact (one_pos_of_zero H hb.symm).ne' h1
    have hzero : Segment.value b z = 0 := by
      conv_lhs => rw [he]
      simp only [Segment.value, eval₂_mul, eval₂_X] at hv ⊢
      rw [hv, mul_zero]
    rcases lt_trichotomy z.re 0 with hr | hr | hr
    · exact hr
    · have haxis : z = axis z.im := by apply Complex.ext <;> simp [axis, hr]
      have hn := H.order
      have hnz : z.im ≠ 0 := by
        intro h
        apply hz'
        rw [haxis, h]
        simp [axis]
      have ht := (coeff_eq_zero_of_natDegree_lt (H.degree.trans_lt (Nat.lt_succ_self _))).symm.le
      exact (RawBox.no_axis_root H.stable H.failed (by omega) H.ne
        (H.degree.trans (Nat.le_succ _)) ht H.pair hnz (haxis ▸ hzero)).elim
    · obtain ⟨p, hm, hd, hs, hw⟩ := H.source
      have hright := weak_ratio_interior hm hd hs H.degree H.ne hw hr
      simp [hzero] at hright
  · exact ⟨0, b, by decide, by simp, H.hurwitz hb⟩

theorem coprime (H : Weak K b) : IsCoprime (evenAxis b) (oddAxis b) := by
  obtain ⟨e, d, he, heq, hd⟩ := factor H
  exact isCoprime_axes_of_hurwitz_factor he heq hd

theorem inner (H : Weak K b) {j : ℕ} (hl : 0 < j) (hu : j ≤ n - 1) : 0 < b.coeff j := by
  obtain ⟨e, d, he, heq, hd⟩ := factor H
  obtain ⟨hp, hb⟩ := H.lead
  have hd₀ : d ≠ 0 := by intro h; simp [heq, h] at hp
  have hp' : 0 < d.leadingCoeff := by
    simpa [heq, leadingCoeff_mul, leadingCoeff_pow] using hp
  have hdeg : b.natDegree = e + d.natDegree := by
    rw [heq, natDegree_mul (pow_ne_zero _ X_ne_zero) hd₀, natDegree_X_pow]
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · rw [heq, pow_zero, one_mul]
    exact Hurwitz.hurwitz_coeff_pos hd hp' j (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [heq, pow_one, coeff_X_mul]
    exact Hurwitz.hurwitz_coeff_pos hd hp' i (by omega)

theorem lift (H : Weak K b) {P : ℝ[X]} (hd : P.natDegree ≤ n - 1) :
    ∃ f : ℝ[X], f.natDegree ≤ n ∧ Loss.det b f = P := by
  have hn := H.order
  exact Loss.lift_det hn H.degree (inner H (by omega) le_rfl).ne' (coprime H) hd

private theorem same_factor {P Q U V : ℝ[X]} (hc : IsCoprime P Q)
    (hp : P ≠ 0) (hd : U.natDegree ≤ P.natDegree) (he : Q * U = P * V) :
    ∃ c : ℝ, U = P * C c ∧ V = Q * C c := by
  obtain ⟨q, hq⟩ := hc.dvd_of_dvd_mul_left
    (show P ∣ Q * U by rw [he]; exact dvd_mul_right _ _)
  have hz : q.natDegree = 0 := by
    by_cases h : q = 0
    · simp [h]
    rw [hq, natDegree_mul hp h] at hd
    omega
  rw [eq_C_of_natDegree_eq_zero hz] at hq
  refine ⟨q.coeff 0, hq, ?_⟩
  apply mul_left_cancel₀ hp
  rw [← he, hq]
  ring

/-- The determinant kernel is exactly the line of the reference. -/
theorem kernel (H : Weak K b) (hd : f.natDegree ≤ n) (he : Loss.det b f = 0) :
    ∃ c : ℝ, f = b * C c := by
  have h : evenAxis b * oddAxis f = oddAxis b * evenAxis f := sub_eq_zero.mp he
  have hn := H.order
  have ht := (inner H (j := n - 1) (by omega) le_rfl).ne'
  have hboth : ∃ c : ℝ, evenAxis f = evenAxis b * C c ∧ oddAxis f = oddAxis b * C c := by
    rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
    · have ho : (oddAxis b).coeff ((n - 1) / 2) ≠ 0 := by
        rw [coeff_oddAxis, show 2 * ((n - 1) / 2) + 1 = n - 1 by omega]
        exact mul_ne_zero (by positivity) ht
      have hnz : oddAxis b ≠ 0 := fun he ↦ ho (by simp [he])
      obtain ⟨c, h₁, h₂⟩ := same_factor (coprime H).symm hnz
        ((oddAxis_degree_le hd).trans (le_natDegree_of_ne_zero ho)) h
      exact ⟨c, h₂, h₁⟩
    · have hv : (evenAxis b).coeff (n / 2) ≠ 0 := by
        rw [coeff_evenAxis, show 2 * (n / 2) = n - 1 by omega]
        exact mul_ne_zero (by positivity) ht
      have hnz : evenAxis b ≠ 0 := fun he ↦ hv (by simp [he])
      exact same_factor (coprime H) hnz
        ((evenAxis_degree_le hd).trans (le_natDegree_of_ne_zero hv)) h.symm
  obtain ⟨c, hE, hO⟩ := hboth
  refine ⟨c, ?_⟩
  have ha := assemble_axes f
  rw [hE, hO] at ha
  rw [← assemble_axes b, ← ha]
  simp only [assemble, mul_comp, C_comp, map_mul, expand_C]
  ring

end

end SPR.General.Essential
