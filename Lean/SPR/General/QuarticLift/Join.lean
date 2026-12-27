import SPR.General.QuarticLift.Surface
import SPR.General.QuarticLift.Matching
import SPR.General.QuarticLift.Bounded
import SPR.General.QuarticLift.Stable

/-!
# An exact degree numerator for the whole positive scale interval
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)} {R P : ℝ} {x : RowSpace (m + 4)}

theorem Match.all (hm : Match J x R P) (hp : 0 < P) :
    ∀ᶠ e : ℝ in 𝓝 0, 0 < e → ∀ a ∈ Icc J.lower J.upper, ∀ w, 0 < low a x R P e w := by
  obtain ⟨d, hd, hf⟩ := uniform_high hp hm.last hm.far
  filter_upwards [bounded d⁻¹ hm.old] with e hb
  intro he a ha w
  rw [← low_abs]
  rcases le_or_gt |w| d⁻¹ with h|h
  · exact hb _ ha _ ⟨abs_nonneg _, h⟩
  have hw := (inv_pos.mpr hd).trans h
  let u := (|w| * e) ^ 2
  have hu : 0 < u := sq_pos_of_pos (mul_pos hw he)
  have hg : Real.sqrt u / e = |w| := by
    unfold u
    rw [ Real.sqrt_sq (mul_pos hw he).le, mul_div_cancel_right₀ _ he.ne']
  have hi : ‖axis (-(e / Real.sqrt u))‖ < d := by
    rw [← (rescale he hu).2.1, hg, norm_inv]
    have hnorm : ‖axis |w|‖ = |w| := by simp [axis]
    rw [hnorm]
    exact (inv_lt_comm₀ hw hd).mpr h
  have hc := pairing_eq a x R P he hu
  rw [hg] at hc
  rw [hc]
  exact mul_pos (hf a ha e u hu.le hi)
    (Complex.normSq_pos.mpr (pow_ne_zero _ (axis_ne_zero hw.ne')))

theorem degree (hx : 0 < top x) {e : ℝ} (he : 0 < e) :
    (candidate x e).natDegree = m + 4 := by
  apply polynomial_degree
  change weight e (Fin.last (m + 4)) * top x ≠ 0
  simpa [weight] using (mul_pos he hx).ne'

/-- A strict match produces a single exact degree numerator for each
sufficiently small scale. All admissible R above the rate and below
twice P times the largest possible old leader work. -/
theorem success (hs : J.Stable) (hl : lower J < upper J) (hh : Strict J)
    (hr : rate J < R) (hr' : R < 2 * scale J * upper J) :
    ∀ᶠ e : ℝ in 𝓝 0, ∀ he : 0 < e,
      let K := family J ((rate_pos J).trans hr) (scale_pos J) (sq_pos_of_pos he)
      K.Stable ∧ K.Solved := by
  obtain ⟨x, hx⟩ := matching hl hh hr hr'
  have ht : Tendsto (fun e : ℝ ↦ e ^ 2) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.pow 2 : Continuous (fun e : ℝ ↦ e ^ 2)).tendsto 0
  have hsg := stable hs ((rate_pos J).trans hr) (scale_pos J) (gap J hr)
  filter_upwards [ht.eventually hsg, hx.all (scale_pos J)] with e hst hh
  intro he
  have he' := sq_pos_of_pos he
  have hj := hst he'
  refine ⟨hj, _, degree hx.last he', fun a ha ↦
    (Segment.frequencySPR_iff_pairing_pos (hj a ha)).mpr ?_⟩
  obtain ⟨v, hv, rfl⟩ := (contains ((rate_pos J).trans hr) (scale_pos J) he').mp ha
  exact hh he v hv

end
end SPR.General.QuarticLift
