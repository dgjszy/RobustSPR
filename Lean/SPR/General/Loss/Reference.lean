import SPR.General.Loss.Parity
import SPR.General.ParityCoprime
import SPR.General.ContactAxes
import SPR.General.PairingContacts

/-!
# A common weak numerator with both axes active

All statements are uniform in the order. The reference can be the unit
weak vector selected at first loss or any given nonzero weak polynomial.
Its coefficients strictly between the two ends are positive. At an
interior contact it fixes the actual denominator uniquely.
-/

namespace SPR.General.Loss

open Polynomial Set RadiusBound

noncomputable section

variable {n : ℕ} {K : Box n} {b : ℝ[X]}

/-- The hypotheses on an actual numerator used by the contact arguments. -/
structure Reference (K : Box n) (b : ℝ[X]) : Prop where
  order : 3 ≤ n
  stable : K.Stable
  even : Active K 0
  odd : Active K 1
  ne : b ≠ 0
  degree : b.natDegree ≤ n
  weak : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w

namespace Reference

theorem of_failure (hn : 3 ≤ n) (hs : K.Stable) (hf : ¬ K.HasSPR)
    (hb : b ≠ 0) (hd : b.natDegree ≤ n)
    (hw : ∀ a, K.Contains a → ∀ w : ℝ, 0 ≤ ratioRe a b w) : Reference K b := by
  obtain ⟨he,ho⟩ := active_of_failure (by omega) hs hf
  exact ⟨hn,hs,he,ho,hb,hd,hw⟩

/-- The reference retains the original weak vector and every original frequency. -/
theorem of_certificate (hn : 3 ≤ n) (hs : K.Stable) (hf : ¬ K.HasSPR)
    (D : K.ContactCertificate) : Reference K (numeratorPoly D.weak) := by
  refine of_failure hn hs hf ?_ (natDegree_numeratorPoly_le _) ?_
  · intro hz
    have he : D.weak = 0 := by
      funext j
      exact (coeff_numeratorPoly D.weak j).symm.trans (by rw [hz,coeff_zero]; rfl)
    simpa [he] using D.weak_norm
  intro a ha w
  have hp : 0 < 1 + w ^ 2 := by positivity
  have hu : w ^ 2 / (1 + w ^ 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).2 (by linarith)⟩
  have hrow := D.weak_nonneg _ (K.compactRow_mem ha hu)
  rw [rowDot_at_frequency ha.2.1.le] at hrow
  have hpair : 0 ≤ Segment.pairing a (numeratorPoly D.weak) w :=
    by simpa only [zero_mul] using (le_div_iff₀ (pow_pos hp n)).mp hrow
  change 0 ≤ (Segment.value (numeratorPoly D.weak) (axis w) / Segment.value a (axis w)).re
  rw [show (Segment.value (numeratorPoly D.weak) (axis w) / Segment.value a (axis w)).re =
      Segment.pairing a (numeratorPoly D.weak) w / Complex.normSq (Segment.value a (axis w))
    from Segment.real_ratio a (numeratorPoly D.weak) w]
  exact div_nonneg hpair (Complex.normSq_nonneg _)

variable (h : Reference K b)

include h

theorem lead : 0 < b.leadingCoeff ∧ n ≤ b.natDegree + 1 := by
  have hc := K.contains_monicPoly K.lower (fun j ↦ ⟨le_rfl,K.ordered j⟩)
  exact weak_numerator_degree hc.1 hc.2.1 (h.stable _ hc) h.degree h.ne (h.weak _ hc)

theorem degree_cases : b.natDegree = n - 1 ∨ b.natDegree = n := by
  have := h.lead.2
  have := h.degree
  omega

theorem factor : ∃ e : ℕ, ∃ d : ℝ[X], e ≤ 1 ∧ b = X ^ e * d ∧ IsHurwitz d :=
  weak_factor_hurwitz h.stable h.ne h.degree h.weak h.even h.odd

theorem coprime : IsCoprime (evenAxis b) (oddAxis b) := by
  obtain ⟨e,d,he,heq,hd⟩ := h.factor
  exact isCoprime_axes_of_hurwitz_factor he heq hd

theorem coeff_pos {k : ℕ} (h₁ : 1 ≤ k) (h₂ : k ≤ b.natDegree) :
    0 < b.coeff k := by
  obtain ⟨e,d,he,heq,hd⟩ := h.factor
  obtain ⟨hp,-⟩ := h.lead
  have hd₀ : d ≠ 0 := by
    intro h₀
    simp [heq,h₀] at hp
  have hp' : 0 < d.leadingCoeff := by
    simpa [heq, leadingCoeff_mul,leadingCoeff_pow] using hp
  have hdeg : b.natDegree = e + d.natDegree := by
    rw [heq,natDegree_mul (pow_ne_zero _ X_ne_zero) hd₀,natDegree_X_pow]
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · rw [heq,pow_zero,one_mul]
    exact Hurwitz.hurwitz_coeff_pos hd hp' k (by omega)
  · obtain ⟨j,rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1,by omega⟩
    rw [heq,pow_one,coeff_X_mul]
    exact Hurwitz.hurwitz_coeff_pos hd hp' j (by omega)

theorem inner_pos : 0 < b.coeff 1 ∧ 0 < b.coeff (n - 1) := by
  have := h.order
  have := h.lead.2
  exact ⟨h.coeff_pos le_rfl (by omega),h.coeff_pos (by omega) (by omega)⟩

theorem axes_ne {a : ℝ[X]} (ha : K.Contains a) {w : ℝ} (hw : w ≠ 0)
    (hc : Segment.pairing a b w = 0) :
    (evenAxis b).eval (w ^ 2) ≠ 0 ∧ (oddAxis b).eval (w ^ 2) ≠ 0 := by
  have := h.order
  have := h.lead.2
  exact weak_contact_axis_values_ne_zero h.stable ha h.ne (by omega) h.degree
    h.weak h.even h.odd hw hc

theorem vertex {a : ℝ[X]} (ha : K.Contains a) {w : ℝ} (hw : w ≠ 0)
    (hc : Segment.pairing a b w = 0) : a = contactVertex K b w := by
  obtain ⟨he,ho⟩ := h.axes_ne ha hw hc
  exact eq_contactVertex_of_active_axes h.stable ha h.weak hw hc he ho

end Reference

end
end SPR.General.Loss

