import SPR.General.QuarticLift.Gap
import SPR.General.QuarticLift.Escape

/-!
# Full stability after freezing three new coefficients
-/

namespace SPR.General.QuarticLift

noncomputable section

open Polynomial WideBoxes Set Filter
open scoped Topology

variable {n m : ℕ} {K : RawBox n} {a b : ℝ[X]}

variable {J : RawBox (m + 1)} {R P : ℝ}

/-- A fixed ball captures all possible closed right half plane zeros,
uniformly in the old box and in the new scale. -/
theorem confined (hg : Gap J R P) (hp : 0 < P) :
    ∃ r : ℝ, ∀ v ∈ Icc J.lower J.upper, ∀ ε : ℝ, 0 < ε → ∀ z : ℂ, 0 ≤ z.re →
      Segment.value (source (m + 1) (polynomial v) R P ε) z = 0 → ‖z‖ ≤ r := by
  obtain ⟨d, hd, hh⟩ := hg.bound
  refine ⟨d⁻¹, fun v hv ε he z hz h ↦ ?_⟩
  by_contra! hlarge
  have hn := (inv_pos.mpr hd).trans hlarge
  have hz' := norm_pos_iff.mp hn
  have hsmall : ‖z⁻¹‖ < d := by
    rw [norm_inv]
    exact (inv_lt_comm₀ hn hd).mpr hlarge
  rw [value_source v hz'] at h
  have hroot := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hz')
  have ht : 0 < top (rest v) := (J.positive _).trans_le (hv.1 _)
  have hb : 0 < top v := (J.positive _).trans_le (hv.1 _)
  have hr := pos_of_mul_pos_right (ht.trans (hg v hv)) hb.le
  obtain ⟨x, hx, hbad⟩ := escape hz hz' hr hp he hroot
  obtain ⟨h1, h2⟩ := hh v hv z⁻¹ x hsmall (by simpa [residual] using hx)
  exact hbad.elim h1.not_ge h2.not_ge

/-- The original intervals are independent throughout. Strict stability
holds for every sufficiently small positive scale. -/
theorem stable (hs : J.Stable) (hr : 0 < R) (hp : 0 < P) (hg : Gap J R P) :
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ he : 0 < ε, (family J hr hp he).Stable := by
  obtain ⟨r, hb⟩ := confined hg hp
  let D := {z : ℂ | 0 ≤ z.re} ∩ Metric.closedBall (0 : ℂ) r
  have hc : IsCompact D := (isCompact_closedBall (0 : ℂ) r).inter_left
    (isClosed_le continuous_const Complex.continuous_re)
  have ho : IsOpen {ε : ℝ | ∀ p ∈ Icc J.lower J.upper ×ˢ D,
      Segment.value (source (m + 1) (polynomial p.1) R P ε) p.2 ≠ 0} :=
    isOpen_universal_compact (isCompact_Icc.prod hc)
      (isOpen_ne_fun (source_continuous R P) continuous_const)
  have h0 : (0 : ℝ) ∈ {ε : ℝ | ∀ p ∈ Icc J.lower J.upper ×ˢ D,
      Segment.value (source (m + 1) (polynomial p.1) R P ε) p.2 ≠ 0} := by
    intro p h
    simpa [source] using Segment.value_ne_zero (hs _ (member h.1)) h.2.1
  filter_upwards [ho.mem_nhds h0] with ε h
  intro he a ha z hz
  obtain ⟨v, hv, rfl⟩ := (contains hr hp he).mp ha
  by_contra! hz'
  have hroot : Segment.value (source (m + 1) (polynomial v) R P ε) z = 0 := by
    simpa only [IsRoot, eval_map, Segment.value] using hz
  have hle := hb v hv ε he z hz' hroot
  exact h (v, z) ⟨hv, hz', Metric.mem_closedBall.mpr (by simpa using hle)⟩ hroot

end
end SPR.General.QuarticLift
