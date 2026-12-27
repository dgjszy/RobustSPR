import SPR.N9.Interval.Gain

/-!
# An envelope for a pair of quadratic factors from one early chord and a late derivative
-/

namespace SPR.N9.Interval

noncomputable section


open SPR.N8.Twin

variable {a b c d t r y : ℝ} {L M : Pair}

theorem intercept (L : Pair) (hab : a < b) :
    b * L.val a ≤ a * L.val b ↔ L.p ≤ a * b := by
  unfold Pair.val quad
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hab)
    linarith only [h]
  intro h
  linarith only [mul_le_mul_of_nonneg_left h (sub_pos.mpr hab).le]

theorem paid (ha : 0 < a) (hab : a < b) (hr : 0 ≤ r)
    (hl : 0 < L.val a) (hn : 0 < M.val b)
    (he : b * (b + r) * (L.val a * M.val a) ≤ a * (a + r) * (L.val b * M.val b))
    (hg : M.val b ≤ M.val a) :
    b * (b + r) * L.val a ≤ a * (a + r) * L.val b ∧ L.p ≤ a * b := by
  have hp := ha.trans hab
  have h₁ : b * (b + r) * L.val a ≤ a * (a + r) * L.val b := by
    apply le_of_mul_le_mul_right _ hn
    linarith only [he,mul_le_mul_of_nonneg_left hg (show 0 ≤ b * (b + r) * L.val a by positivity)]
  refine ⟨h₁,(intercept L hab).mp ?_⟩
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg ha hr)
  linarith only [h₁,mul_pos (sub_pos.mpr hab) (mul_pos hp hl)]

theorem single (ha : 0 < a) (hab : a < b) (hr : 0 ≤ r)
    (hl : 0 < L.val a) (he : b * (b + r) * L.val a ≤ a * (a + r) * L.val b)
    (hp : L.p ≤ a * b) (ht : b ≤ t) (hd : t ≤ d) :
    L.val t * (d * (d + r)) ≤ L.val d * (t * (t + r)) := by
  have hb := ha.trans hab
  have h₀ := fast L ha hab hl ((intercept L hab).mpr hp)
  have h₁ : (b + r) * (L.val a / a) ≤ (a + r) * (L.val b / b) := by
    field_simp
    linarith only [he]
  have h₂ := h₀.compare (add_pos_of_pos_of_nonneg ha hr) h₁ ht hd
  have hx := hb.trans_le ht
  have hz := hx.trans_le hd
  field_simp at h₂
  linarith only [h₂]

/-- Both increasing factors, a late conjugate pair and extra double roots
are covered by the same inequality. Only the smaller intercept is charged. -/
theorem envelope (ha : 0 < a) (hab : a < b) (hbc : b ≤ c)
    (hct : c ≤ t) (htd : t ≤ d) (hdy : d < y) (hr : 0 ≤ r)
    (hl : 0 < L.val a) (hm : 0 < M.val a)
    (hk : 0 < L.val b) (hn : 0 < M.val b) (ho : L.p ≤ M.p)
    (he : b * (b + r) * (L.val a * M.val a) ≤ a * (a + r) * (L.val b * M.val b))
    (hs : L.p ≤ a * b → M.val c * (y - d) ^ 2 ≤ M.val d * (y - c) ^ 2) :
    L.val t * M.val t * (d * (d + r) * (y - d) ^ 2) ≤
      L.val d * M.val d * (t * (t + r) * (y - t) ^ 2) := by
  have hp := ha.trans hab
  have hbt := hbc.trans hct
  have ht := hp.trans_le hbt
  have hd := ht.trans_le htd
  have hf : L.val a ≤ L.val b := by
    rcases le_total (L.val a) (L.val b) with h|h
    · exact h
    have hv := paid ha hab hr hm hk (L := M) (M := L) (by linarith only [he]) h
    have h₀ := (intercept L hab).mpr (ho.trans hv.2)
    apply le_of_mul_le_mul_left _ ha
    exact (mul_le_mul_of_nonneg_right hab.le hl.le).trans h₀
  rcases le_total (M.val a) (M.val b) with hg|hg
  · have h₁ := both ha hab hr hl hm hf hg he hbt htd
    have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hdy.le) (sub_le_sub_left htd y) 2
    rw [← mul_assoc (L.val t * M.val t),← mul_assoc (L.val d * M.val d)]
    exact mul_le_mul h₁ h₂ (sq_nonneg _)
      (mul_nonneg (mul_nonneg (L.nn hd.le) (M.nn hd.le)) (by positivity))
  obtain ⟨h₁,h₂⟩ := paid ha hab hr hl hn he hg
  have h₃ := single ha hab hr hl h₁ h₂ hbt htd
  have h₄ := late M (hp.trans_le hbc) hct htd hdy (hs h₂)
  rw [mul_mul_mul_comm (L.val t),mul_mul_mul_comm (L.val d)]
  exact mul_le_mul h₃ h₄ (mul_nonneg (M.nn ht.le) (sq_nonneg _))
    (mul_nonneg (L.nn hd.le) (by positivity))
end
end SPR.N9.Interval

