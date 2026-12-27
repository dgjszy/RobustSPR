import SPR.General.Regular.Phase
import SPR.General.Loss.Spectrum
import SPR.General.WideBoxes.BandTails

/-!
# Physical corner spectra and the cost of contacts

All spectra are taken in squared frequency. Strict positivity at either
endpoint follows from the full degrees and positive coefficients. At an
interior zero neither parity block of either polynomial can vanish.
-/

namespace SPR.General.Regular

open Polynomial WideBoxes RadiusBound

variable {n : ℕ} {K : RawBox n} {a b h : ℝ[X]}

noncomputable section

theorem edge_zero (K : RawBox n) (e : Bool) : 0 < (edge K false e).eval 0 := by
  rw [← vertex_even K e e, ← coeff_zero_eq_eval_zero, coeff_evenAxis, pow_zero, one_mul]
  exact K.coeff_pos (vertex_mem K e e) 0

theorem edge_even_degree (K : RawBox n) (e : Bool) :
    (edge K false e).natDegree ≤ n / 2 := by
  rw [← vertex_even K e e]
  exact evenAxis_degree_le (vertex_mem K e e).1.le

theorem edge_odd_degree (K : RawBox n) (o : Bool) :
    (edge K true o).natDegree ≤ (n - 1) / 2 := by
  rw [← vertex_odd K o o]
  exact oddAxis_degree_le (vertex_mem K o o).1.le

namespace Diagram

variable (D : Diagram n)

/-- The actual spectrum of the indicated corner. -/
def spec (e o : Bool) := pairingSpectrum n (vertex D.K e o) D.ref

theorem spec_top (e o : Bool) : 0 < (D.spec e o).coeff n := by
  rw [spec, Loss.spectrum_coeff le_rfl, pairingCoeff_at_top (vertex_mem D.K e o).1.le
    D.data.degree]
  exact mul_pos (D.data.positive le_rfl) (D.K.coeff_pos (vertex_mem D.K e o) (Fin.last n))

theorem spec_degree (e o : Bool) : (D.spec e o).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero (pairingSpectrum_degree_le _ _ _)
    (D.spec_top e o).ne'

theorem spec_lead (e o : Bool) : 0 < (D.spec e o).leadingCoeff := by
  rw [leadingCoeff, D.spec_degree]
  exact D.spec_top e o

theorem spec_origin (e o : Bool) : 0 < (D.spec e o).eval 0 := by
  rw [spec, ← coeff_zero_eq_eval_zero, Loss.spectrum_coeff (Nat.zero_le _), pairingCoeff_at_zero]
  exact mul_pos (D.data.positive (Nat.zero_le _)) (D.K.coeff_pos (vertex_mem D.K e o) 0)

theorem spec_pair (e o : Bool) {t : ℝ} (ht : 0 ≤ t) :
    (D.spec e o).eval t = Segment.pairing (vertex D.K e o) D.ref (Real.sqrt t) := by
  rw [spec, ← pairingSpectrum_eval_frequency (vertex_mem D.K e o).1.le D.data.degree,
    Real.sq_sqrt ht]

theorem spec_eval (e o : Bool) (t : ℝ) (ht : 0 ≤ t) :
    (D.spec e o).eval t = (evenAxis D.ref).eval t * (edge D.K false e).eval t +
      t * (oddAxis D.ref).eval t * (edge D.K true o).eval t := by
  rw [D.spec_pair e o ht, pairing_axes, Real.sq_sqrt ht, vertex_even, vertex_odd]

theorem spec_nonneg (e o : Bool) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (D.spec e o).eval t := by
  rw [D.spec_pair e o ht]
  exact D.data.pair _ (vertex_mem D.K e o) _

theorem spec_hit (i : Fin (n + 1)) {e o : Bool} (hr : D.rows.source i = vertex D.K e o) :
    (D.spec e o).eval (D.t i) = 0 := by
  rw [spec, t, pairingSpectrum_eval_frequency (vertex_mem D.K e o).1.le D.data.degree, ← hr]
  exact (D.rows.contact i).zero

/-- Positive-frequency zeros are strictly away from the four parity axes. -/
theorem spec_off {e o : Bool} {t : ℝ} (ht : 0 < t) (hz : (D.spec e o).eval t = 0) :
    (evenAxis D.ref).eval t ≠ 0 ∧ (oddAxis D.ref).eval t ≠ 0 ∧
    (edge D.K false e).eval t ≠ 0 ∧ (edge D.K true o).eval t ≠ 0 := by
  rw [D.spec_pair e o ht.le] at hz
  obtain ⟨l, R⟩ := D.data.toWeak.contact (vertex_mem D.K e o) (Real.sqrt_pos.mpr ht) hz
  have he := R.even
  have ho := R.odd
  obtain ⟨hE, hO⟩ := D.data.toWeak.axes R.mem R.pos R.zero
  rw [Real.sq_sqrt ht.le] at he ho hE hO
  rw [vertex_even] at he
  rw [vertex_odd] at ho
  exact ⟨hE, hO, he.symm ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ht.ne') hO) R.height,
    ho.symm ▸ mul_ne_zero hE R.height⟩

theorem spec_at_even_zero {e : Bool} (o : Bool) {t : ℝ} (ht : 0 < t)
    (hz : (edge D.K false e).eval t = 0) :
    0 < t * (oddAxis D.ref).eval t * (edge D.K true o).eval t := by
  have hp := lt_of_le_of_ne (D.spec_nonneg e o t ht.le)
    fun h ↦ (D.spec_off ht h.symm).2.2.1 hz
  rwa [D.spec_eval e o t ht.le, hz, mul_zero, zero_add] at hp

/-- Repeated uses of one actual source at different rows cost two degrees each. -/
theorem capacity {e o : Bool} (S : Finset (Fin (n + 1)))
    (he : ∀ i ∈ S, D.rows.source i = vertex D.K e o) : S.card ≤ n / 2 := by
  classical
  rw [← Finset.card_image_of_injective S D.increasing.injective]
  apply card_nonnegative_contacts_le (p := D.spec e o) _ (D.spec_degree e o).le
    (D.spec_nonneg e o)
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨D.pos i, D.spec_hit i (he i hi)⟩
  · intro h
    exact (D.spec_top e o).ne' (by rw [h, coeff_zero])

end Diagram
end
end SPR.General.Regular
