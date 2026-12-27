import SPR.N9.LastHermite.Width

/-!
# An extra factor in the Hermite inequality

The cancelled weight has an affine part. Its slope cancels in the
jet difference. Restoring the pole at b produces a positive multiple
of the second difference, available to absorb a growing multiplier.
-/
namespace SPR.N9.LastHermite
noncomputable section
open PinCone Set Filter Topology Polynomial SPR.N8

variable {s b p q r A B : ℝ} {f H : ℝ → ℝ}

/-- First and higher comparisons at the same two points. -/
structure Budget (p q b Hp Hq A B : ℝ) : Prop where
  slope : B ≤ 0
  support : 0 ≤ Hp - Hq + (q - p) * B
  third : (p - b) * defect (q - p) Hp A Hq B +
    (q - p) * (Hp - Hq + (q - p) * B) ≤ 0

theorem restore (hf : Cone s (-b) f) (hr : 0 ≤ r) (hb : 0 < b)
    (he : ∀ t, b < t → (t - b) * H t = r * t + f (-t))
    (hp : b < p) (hpq : p < q) (hs : s < -q)
    (hA : HasDerivAt H A p) (hB : HasDerivAt H B q) :
    Budget p q b (H p) (H q) A B := by
  have hq := hp.trans hpq
  have ht : -q ∈ Ioo s (-b) := ⟨hs, neg_lt_neg hq⟩
  obtain ⟨u, v, hu, hv, hv₀, hu₂, hu₃⟩ := data hf
    ⟨hs.trans (neg_lt_neg hpq), neg_lt_neg hp⟩ ht hpq
  have line {x d w : ℝ} (hx : b < x) (hd : HasDerivAt H d x)
      (hw : HasDerivAt (fun t => f (-t)) w x) : w = H x + (x - b) * d - r := by
    have hr' := ((hasDerivAt_id' x).sub_const b).mul hd
    have h := (((hasDerivAt_id' x).const_mul r).add hw).unique
      (hr'.congr_of_eventuallyEq (by
        filter_upwards [lt_mem_nhds hx] with t ht'
        exact (he _ ht').symm))
    linarith only [h]
  have e₁ := line hp hA hu
  have e₂ := line hq hB hv
  have h₁ := he p hp
  have h₂ := he q hq
  have hl : H q ≥ r := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hq)
    linarith only [h₂, hf.nn ht, mul_nonneg hr hb.le]
  have hn : B ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr hq)
    linarith only [e₂, hl, hv₀]
  refine ⟨hn, ?_, ?_⟩
  · apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hp)
    rw [e₂] at hu₂
    linarith only [h₁, h₂, hu₂, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (q - p)) hn]
  · rw [e₁, e₂] at hu₃
    unfold defect at *
    linarith only [h₁, h₂, hu₃]

end
end SPR.N9.LastHermite
