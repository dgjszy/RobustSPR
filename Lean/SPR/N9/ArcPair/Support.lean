import SPR.N9.Terminal.Weak

/-!
# Increasing functions with an upper tangent at the second contact
-/
namespace SPR.N9.ArcPair
noncomputable section
open Filter Topology

/-- Retain only the two positive values and the upper support at the later point. -/
structure Supported (p q : ℝ) (f : ℝ → ℝ) : Prop where
  pos : 0 < f p
  upper : 0 < f q
  rising : ∃ a : ℝ, 0 < a ∧ HasDerivAt f a q ∧ f p ≤ f q - (q - p) * a

variable {p q : ℝ} {f g : ℝ → ℝ}

theorem Supported.move (h : Supported p q f) (hp : f p = g p)
    (he : f =ᶠ[𝓝 q] g) : Supported p q g := by
  obtain ⟨a, ha, hd, hs⟩ := h.rising
  have eq := he.self_of_nhds
  refine ⟨hp ▸ h.pos, eq ▸ h.upper, a, ha, hd.congr_of_eventuallyEq he.symm,?_⟩
  rw [← hp,← eq]
  exact hs

theorem Supported.combine {a b : ℝ} (hf : Supported p q f) (hg : Supported p q g)
    (ha : 0 < a) (hb : 0 < b) :
    Supported p q (fun t => a * f t + b * g t) := by
  obtain ⟨x, hx, dx, ex⟩ := hf.rising
  obtain ⟨y, hy, dy, ey⟩ := hg.rising
  refine ⟨add_pos (mul_pos ha hf.pos) (mul_pos hb hg.pos),
    add_pos (mul_pos ha hf.upper) (mul_pos hb hg.upper), _,
    add_pos (mul_pos ha hx) (mul_pos hb hy),
    (dx.const_mul a).add (dy.const_mul b),?_⟩
  linear_combination a * ex + b * ey

/-- The building block for either an interlacing pair or a triple. -/
theorem one_pole {a b c r : ℝ} (hr : r < p) (hp : p < q) (hc : 0 < c)
    (ha : 0 ≤ a) (fp : 0 < a * p + b - c / (p - r)) (fq : 0 < a * q + b - c / (q - r)) :
    Supported p q (fun t => a * t + b - c / (t - r)) := by
  have hu := sub_pos.mpr hr
  have hv := sub_pos.mpr (hr.trans hp)
  have dh : HasDerivAt (fun t : ℝ => t - r) 1 q := (hasDerivAt_id' q).sub_const _
  have de : HasDerivAt (fun t : ℝ => a * t + b - c / (t - r)) (a + c / (q - r) ^ 2) q := by
    convert (((hasDerivAt_id' q).const_mul a).add_const b).sub
      ((hasDerivAt_const q c).div dh hv.ne') using 1
    ring
  refine ⟨fp, fq, _, add_pos_of_nonneg_of_pos ha (div_pos hc (sq_pos_of_pos hv)), de,?_⟩
  field_simp
  nlinarith only [mul_nonneg hc.le (sq_nonneg (q - p))]

end
end SPR.N9.ArcPair
