import SPR.N9.KeptRoot.Turn

/-!
# Transferring a single supporting line through the remaining factors

The ordinary width and the ratio (l - t) / (j - t) both have nonnegative
first and second Newton differences. It suffices to test the other
factor at two locations and to take just one derivative.
-/
namespace SPR.N9.SixthLine
noncomputable section
open PinCone Set Filter Topology Polynomial

variable {v x j l k a : ℝ} {f b : ℝ → ℝ}

theorem tangent (hc : Cone 0 j b) (hv : v ∈ Ioo 0 j) (hx : x ∈ Ioo 0 j) :
    ∃ d, HasDerivAt b d x ∧ 0 ≤ d ∧ b x + (v - x) * d ≤ b v := by
  obtain ⟨g, hg, eg⟩ := hc.step hx
  obtain ⟨u, hu, eu⟩ := hg.step hx
  have hcont : ContinuousAt g x := hg.cont.continuousAt (isOpen_Ioo.mem_nhds hx)
  refine ⟨g x, ?_, hg.nn hx, ?_⟩
  · rw [hasDerivAt_iff_tendsto_slope]
    apply hcont.continuousWithinAt.tendsto.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx),
      self_mem_nhdsWithin] with t ht hn
    have hn' : t ≠ x := hn
    rw [slope_def_field, eg t ht, add_sub_cancel_left]
    field_simp
  · rw [eg v hv, eu v hv]
    linarith only [mul_nonneg (sq_nonneg (v - x)) (hu.nn hv)]

/-- The comparison need not hold at intermediate points. -/
theorem transfer (hc : Cone 0 j b) (hv : v ∈ Ioo 0 j) (hx : x ∈ Ioo 0 j)
    (h : v < x) (hd : HasDerivAt f a x) (hp : 0 ≤ f v) (hu : f v ≤ f x)
    (hl : f x + (v - x) * a ≤ f v) :
    ∃ d, HasDerivAt (fun t => f t * b t) d x ∧
      f x * b x + (v - x) * d ≤ f v * b v := by
  obtain ⟨d, hb, hn, he⟩ := tangent hc hv hx
  refine ⟨_, hd.mul hb, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hl (hc.nn hx),
    mul_le_mul_of_nonneg_left he hp,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h.le)) hn]

def multiplier (k j l : ℝ) (E : ℝ[X]) (t : ℝ) :=
  k * (1 + (l - j) * (1 / (j - t))) * E.eval t

theorem multiplier_mem {E : ℝ[X]} (hk : 0 ≤ k) (hj : j ≤ l)
    (he : ∀ i, 0 ≤ E.coeff i) : Cone 0 j (multiplier k j l E) :=
  ((Cone.constant k hk).mul ((Cone.constant 1 zero_le_one).add
    ((Cone.constant _ (sub_nonneg.mpr hj)).mul (.pole j le_rfl)))).mul (ordinary le_rfl he)

end
end SPR.N9.SixthLine
