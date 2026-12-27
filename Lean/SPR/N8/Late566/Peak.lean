import SPR.N8.TailPeak.Maximum

/-!
# Comparison of logarithmic jets at the two final contacts
-/

namespace SPR.N8.Late566

noncomputable section

open TailPeak Set Filter Topology

/-- At a local maximum of the positive quotient, the first log slopes agree
and the negative second log derivatives occur in the reverse order. -/
theorem compare {t a b c d : ℝ} {f g : ℝ → ℝ}
    (hf : Log t f a b) (hg : Log t g c d) (hp : 0 < f t)
    (hs : ∀ᶠ x in 𝓝 t, 0 < g x) (hm : IsLocalMax (fun x => f x / g x) t) :
    a = c ∧ d ≤ b := by
  have he := Relative.of_log hf (u := c) (v := d) rfl rfl
  obtain ⟨ha, hb⟩ := he.maximum hg hs.self_of_nhds hs hm
  have ht := (mul_eq_zero.mp ha).resolve_left hp.ne'
  refine ⟨sub_eq_zero.mp ht, ?_⟩
  have hh := nonpos_of_mul_nonpos_right hb hp
  rw [ht] at hh
  linarith only [hh]

/-- Subtract one to use the two zero contacts of the upper corner. -/
theorem peak {p q : ℝ} (hp : p < q) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hs : ∀ t ∈ Icc p q, 0 < g t) (hn : ∀ t ∈ Icc p q, g t ≤ f t)
    (ha : f p = g p) (hb : f q = g q) :
    ∃ t ∈ Ioo p q, IsLocalMax (fun x => f x / g x) t := by
  have hc : ContinuousOn (fun x => f x / g x - 1) (Icc p q) :=
    (hf.continuousOn.div hg.continuousOn (fun t ht => (hs t ht).ne')).sub continuousOn_const
  have hl (t : ℝ) (ht : t ∈ Icc p q) : 0 ≤ f t / g t - 1 :=
    sub_nonneg.mpr ((one_le_div (hs t ht)).mpr (hn t ht))
  obtain ⟨t, ht, h⟩ := interior hp hc (by rw [ha, div_self (hs p (left_mem_Icc.mpr hp.le)).ne',
    sub_self]) (by rw [hb, div_self (hs q (right_mem_Icc.mpr hp.le)).ne', sub_self]) hl
  refine ⟨t, ht, ?_⟩
  filter_upwards [h] with x hx
  exact (sub_le_sub_iff_right 1).mp hx

end
end SPR.N8.Late566
