import SPR.General.Loss.Parity
import SPR.General.ParityCoprime

/-!
# The scalar test at an arbitrary order

For an order `n` reference, the two-block determinant has degree at most
`n - 1`. Both compact endpoints have the same formulas in the even and
odd cases. Coprimality and a nonzero penultimate coefficient make the
map onto, by a single bounded Bézout argument.
-/

namespace SPR.General.Loss

open Polynomial RadiusBound

noncomputable section

/-- Contact determinant of the reference and an arbitrary test numerator. -/
def det (b f : ℝ[X]) := evenAxis b * oddAxis f - oddAxis b * evenAxis f

variable {n : ℕ} {b f : ℝ[X]}

theorem det_degree (hb : b.natDegree ≤ n) (hf : f.natDegree ≤ n) :
    (det b f).natDegree ≤ n - 1 := by
  have he := add_le_add (evenAxis_degree_le hb) (oddAxis_degree_le hf)
  have ho := add_le_add (oddAxis_degree_le hb) (evenAxis_degree_le hf)
  exact (natDegree_sub_le _ _).trans (max_le
    ((natDegree_mul_le ..).trans (he.trans (by omega)))
    ((natDegree_mul_le ..).trans (ho.trans (by omega))))

theorem det_constant (b f : ℝ[X]) :
    (det b f).coeff 0 = b.coeff 0 * f.coeff 1 - b.coeff 1 * f.coeff 0 := by
  simp [det,coeff_evenAxis,coeff_oddAxis]

private theorem sign_product (j : ℕ) : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by
  rw [← mul_pow]
  norm_num

/-- The sign at the leading endpoint is independent of the parity of `n`. -/
theorem det_top (hn : 1 ≤ n) (hb : b.natDegree ≤ n) (hf : f.natDegree ≤ n) :
    (det b f).coeff (n - 1) = b.coeff (n - 1) * f.coeff n - b.coeff n * f.coeff (n - 1) := by
  have h₁ := coeff_mul_add_eq_of_natDegree_le (evenAxis_degree_le hb) (oddAxis_degree_le hf)
  have h₂ := coeff_mul_add_eq_of_natDegree_le (oddAxis_degree_le hb) (evenAxis_degree_le hf)
  rw [show n / 2 + (n - 1) / 2 = n - 1 by omega] at h₁
  rw [show (n - 1) / 2 + n / 2 = n - 1 by omega] at h₂
  rw [det,coeff_sub,h₁,h₂,coeff_evenAxis,coeff_oddAxis,coeff_oddAxis,coeff_evenAxis]
  rcases Nat.mod_two_eq_zero_or_one n with he | he
  · rw [show 2 * (n/2) = n by omega,
      show 2 * ((n - 1)/2) + 1 = n - 1 by omega,
      show n/2 = (n - 1)/2+1 by omega,pow_succ]
    linear_combination (b.coeff (n - 1) * f.coeff n - b.coeff n * f.coeff (n - 1)) *
      sign_product ((n - 1)/2)
  · rw [show 2 * (n/2) = n - 1 by omega, show 2 * ((n - 1)/2) + 1 = n by omega,
      show n/2 = (n - 1)/2 by omega]
    linear_combination (b.coeff (n - 1) * f.coeff n - b.coeff n * f.coeff (n - 1)) *
      sign_product ((n - 1)/2)

/-- Divide only by a reference axis attaining its full degree.
The other test block is controlled by the equation. -/
theorem bounded_bezout {m k : ℕ} {F G H : ℝ[X]} (hc : IsCoprime F G)
    (hm : 0 < m) (hF : F.natDegree = m) (hG : G.natDegree ≤ k)
    (hH : H.natDegree ≤ m + k) :
    ∃ E O : ℝ[X], E.natDegree ≤ m ∧ O.natDegree ≤ k ∧ F * O - G * E = H := by
  obtain ⟨v,w,hvw⟩ := hc
  let E := (-(w * H)) % F
  let Q := (-(w * H)) / F
  let O := v * H - G * Q
  have hd : E + F * Q = -(w * H) := EuclideanDomain.mod_add_div _ _
  have he : E.natDegree ≤ m := by
    have h := natDegree_mod_lt (-(w * H)) (show F.natDegree ≠ 0 by omega)
    exact (h.trans_eq hF).le
  have heq : F * O = H + G * E := by
    calc
      _ = (v * F + w * G) * H - G * (E + F * Q + w * H) + G * E := by
        unfold O
        ring
      _ = _ := by rw [hvw,hd,neg_add_cancel,mul_zero,sub_zero,one_mul]
  have hf : F ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hF
    omega
  have ho : O.natDegree ≤ k := by
    by_cases h : O = 0
    · simp [h]
    have hge : (G * E).natDegree ≤ m + k :=
      (natDegree_mul_le ..).trans ((add_le_add hG he).trans_eq (Nat.add_comm k m))
    have hl := (natDegree_add_le H (G * E)).trans (max_le hH hge)
    rw [← heq,natDegree_mul hf h,hF] at hl
    omega
  exact ⟨E,O,he,ho,sub_eq_iff_eq_add.mpr heq⟩

/-- All tests of degree at most `n-1` lift to physical numerators. -/
theorem lift_det (hn : 3 ≤ n) (hb : b.natDegree ≤ n) (ht : b.coeff (n - 1) ≠ 0)
    (hc : IsCoprime (evenAxis b) (oddAxis b)) {H : ℝ[X]} (hH : H.natDegree ≤ n - 1) :
    ∃ f : ℝ[X], f.natDegree ≤ n ∧ det b f = H := by
  have he := evenAxis_degree_le hb
  have ho := oddAxis_degree_le hb
  have h : ∃ E O : ℝ[X], E.natDegree ≤ n/2 ∧ O.natDegree ≤ (n - 1)/2 ∧
      evenAxis b * O - oddAxis b * E = H := by
    rcases Nat.mod_two_eq_zero_or_one n with hp | hp
    · have hd : (oddAxis b).natDegree = (n - 1)/2 := by
        apply ho.antisymm
        apply le_natDegree_of_ne_zero
        rw [coeff_oddAxis,show 2 * ((n - 1)/2) + 1 = n - 1 by omega]
        exact mul_ne_zero (by positivity) ht
      have hd' : (-H).natDegree ≤ (n - 1)/2 + n/2 := by rw [natDegree_neg]; omega
      obtain ⟨O,E,hO,hE,heq⟩ := bounded_bezout hc.symm (by omega) hd he hd'
      refine ⟨E,O,hE,hO,?_⟩
      rw [← neg_sub,heq,neg_neg]
    · have hd : (evenAxis b).natDegree = n/2 := by
        apply he.antisymm
        apply le_natDegree_of_ne_zero
        rw [coeff_evenAxis,show 2 * (n/2) = n - 1 by omega]
        exact mul_ne_zero (by positivity) ht
      exact bounded_bezout hc (by omega) hd ho (hH.trans (by omega))
  obtain ⟨E,O,hE,hO,hdet⟩ := h
  exact ⟨assemble E O,degree_assemble (by omega) hE hO,
    by rwa [det,even_assemble,odd_assemble]⟩

end
end SPR.General.Loss

