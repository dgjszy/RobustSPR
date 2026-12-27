import SPR.N9.ArcPair.Bound

/-!
# Reading the same gain on both sides of the last two true roots
-/
namespace SPR.N9.ArcPair
noncomputable section

def gap (k : ℝ) (f g F : ℝ → ℝ) (N δ t : ℝ) :=
  k * (f t * g t) * (t - N) - F t * (t - δ)

variable {k p q N δ d : ℝ} {f g F : ℝ → ℝ}

theorem contact (hk : 0 < k) (hp : p < N) (hm : N < δ) (hq : δ < q)
    (hf : Supported p q f) (hg : Supported p q g)
    (df : HasDerivAt F d q)
    (ep : gap k f g F N δ p = 0) (eq : gap k f g F N δ q = 0)
    (hmin : IsLocalMin (gap k f g F N δ) q) :
    F p < F q ∧ (0 < F p - F q + (q - p) * d → 0 < d ∧
      4 * F q * (F p - F q + (q - p) * d) < (q - p) ^ 2 * d ^ 2) := by
  have hpq := hp.trans (hm.trans hq)
  obtain ⟨a, ha, hl, da, h⟩ := product hf hg
  unfold gap at ep eq
  have h₁ := mul_pos hf.pos hg.pos
  have h₂ := mul_pos hf.upper hg.upper
  have h₃ : F p < k * (f p * g p) := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr (hp.trans hm)).le
    linarith only [ep, mul_pos (mul_pos hk h₁) (sub_pos.mpr hm)]
  have h₄ : k * (f q * g q) < F q := by
    apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hq).le
    linarith only [eq, mul_pos (mul_pos hk h₂) (sub_pos.mpr hm)]
  refine price hpq ((mul_pos hk h₂).trans h₄) h₂ ha hl h ?_ ?_
  · calc
      _ < k * (f p * g p) * (f q * g q) := mul_lt_mul_of_pos_right h₃ h₂
      _ = k * (f q * g q) * (f p * g p) := by ring
      _ < _ := mul_lt_mul_of_pos_right h₄ h₁
  have dh := hmin.hasDerivAt_eq_zero (((da.const_mul k).mul
    ((hasDerivAt_id' q).sub_const N)).sub (df.mul ((hasDerivAt_id' q).sub_const δ)))
  change k * (f q * g q * a) * (q - N) + k * (f q * g q) * 1 - (d * (q - δ) + F q * 1) = 0 at dh
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr hq).le
  linarith only [dh, h₄, congrArg (fun t : ℝ => t * a) eq]

end
end SPR.N9.ArcPair
