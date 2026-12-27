import SPR.General.Essential.Translation
import SPR.General.Essential.Hull

/-!
# Limit of strict tests along an inward ray

Normalize the numerator in the compact unit sphere. Keep an additional
closed scalar inequality, which will express the first variation of
any given positive dependence on the original rows.
-/

namespace SPR.General.Essential

open Polynomial WideBoxes Set Regular Filter Metric
open scoped Topology

noncomputable section

variable {n : ℕ} {K : RawBox n} {d : RowSpace n} {N : RowSpace n →ₗ[ℝ] ℝ}

/-- Weak limits preserve any closed scalar test that is valid along the ray
for every strict vector. The inequality need not be strictly feasible. -/
theorem limit (h : ∀ᶠ t : ℝ in 𝓝[>] 0, Good K (t • d))
    (F : RowSpace n → ℝ) (hc : Continuous F)
    (hf : ∀ (t : ℝ), 0 < t → ∀ v : RowSpace n,
      (∀ q ∈ Icc K.lower K.upper, ∀ x ∈ Icc (0 : ℝ) 1,
        0 < rowDot (compactRow (numeratorPoly (q + t • d)) x) v) → 0 ≤ F v) :
    ∃ v : RowSpace n, ‖v‖ = 1 ∧
      (∀ a, K.Contains a → ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ rowDot (compactRow a x) v) ∧
      0 ≤ F v := by
  let U := sphere (0 : RowSpace n) 1
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let S : Set (ℝ × U) := {z | 0 ≤ F z.2.val ∧ ∀ q ∈ Icc K.lower K.upper,
    ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ rowDot (compactRow (numeratorPoly (q + z.1 • d)) x) z.2.val}
  have hs : IsClosed S := by
    have hv : Continuous (fun z : ℝ × U ↦ z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    simp only [S, setOf_and, setOf_forall]
    refine (isClosed_le continuous_const (hc.comp hv)).inter ?_
    refine isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun x ↦
      isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
    have hr : Continuous (fun z : ℝ × U ↦ (q + z.1 • d, x)) := by fun_prop
    exact (continuous_rowDot n).comp (((RawBox.continuous_row n).comp hr).prodMk hv)
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Prod.fst '' S := by
    filter_upwards [h, self_mem_nhdsWithin] with t ht hpos
    obtain ⟨v, hv⟩ := ht
    have hn : v ≠ 0 := by
      intro he
      have ha := hv K.lower ⟨le_rfl, K.ordered⟩ 0 ⟨le_rfl, zero_le_one⟩
      simp [he, rowDot] at ha
    have hp := norm_pos_iff.mpr hn
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ U := by
      rw [show U = sphere (0 : RowSpace n) 1 from rfl, mem_sphere, dist_zero_right]
      unfold u
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hl (q) (hq : q ∈ Icc K.lower K.upper) (x) (hx : x ∈ Icc (0 : ℝ) 1) :
        0 < rowDot (compactRow (numeratorPoly (q + t • d)) x) u := by
      rw [show u = ‖v‖⁻¹ • v from rfl, dot_smul]
      exact mul_pos (inv_pos.mpr hp) (hv _ hq _ hx)
    exact ⟨(t, ⟨u, hu⟩), ⟨hf t hpos u hl, fun q hq x hx ↦ (hl _ hq _ hx).le⟩, rfl⟩
  have hm' : (0 : ℝ) ∈ Prod.fst '' S :=
    (isClosedMap_fst_of_compactSpace S hs).mem_of_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hm
  obtain ⟨⟨t, v⟩, ⟨hv, hw⟩, ht⟩ := hm'
  change t = 0 at ht
  subst t
  refine ⟨v.val, ?_, fun a ha x hx ↦ ?_, hv⟩
  · simpa only [U, mem_sphere, dist_zero_right] using v.property
  · have hq : vec n a ∈ Icc K.lower K.upper :=
      ⟨fun i ↦ (ha.2 i).1, fun i ↦ (ha.2 i).2⟩
    simpa only [zero_smul, add_zero, from_vec ha.1.le] using hw (vec n a) hq x hx

theorem weak_of_rows {v : RowSpace n} (hn : 3 ≤ n) (hs : K.Stable) (hf : ¬K.Solved)
    (hv : ‖v‖ = 1)
    (hp : ∀ a, K.Contains a → ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ rowDot (compactRow a x) v) :
    Weak K (numeratorPoly v) := by
  refine ⟨hn, hs, hf, ?_, natDegree_numeratorPoly_le _, fun a ha w ↦ ?_⟩
  · intro h
    have he : v = 0 := by
      funext i
      rw [← coeff_numeratorPoly v i, h, coeff_zero]
      rfl
    simp [he] at hv
  · have hh : 0 < 1 + w^2 := by positivity
    have hz := hp a ha (w^2 / (1 + w^2)) ⟨by positivity, (div_le_one hh).mpr (by linarith)⟩
    rw [rowDot_at_frequency ha.1.le] at hz
    have h := mul_nonneg hz (pow_pos hh n).le
    rwa [div_mul_cancel₀ _ (pow_pos hh n).ne'] at h

theorem Inward.weak (h : Inward K N) (hn : 3 ≤ n) (hs : K.Stable) (hf : ¬K.Solved) :
    ∃ b : ℝ[X], Weak K b := by
  obtain ⟨d, hd⟩ := h.1
  obtain ⟨v, hv, hp, _⟩ := limit (h.2 d hd) (fun _ ↦ 0) continuous_const
    (fun _ _ _ _ ↦ le_rfl)
  exact ⟨_, weak_of_rows hn hs hf hv hp⟩

end

end SPR.General.Essential
