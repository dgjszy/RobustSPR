import SPR.N8.Late566.Window

/-!
# The contact at p is before the residual radius
-/

namespace SPR.N8.Late566

noncomputable section

open TailPeak Polynomial Set Filter Topology

namespace Window

variable (W : Window) {t : ℝ} (ht : W.p < t)

include ht

theorem slope (hm : 0 ≤ W.L.m) (hl : 0 < W.L.val t) : W.B t ^ 2 ≤ 4 * W.C t := by
  unfold B C
  have hp := W.tp ht
  field_simp
  linarith only [W.L.lower hm t]

theorem drop (hm : 0 ≤ W.L.m) (hn : 0 < W.num t)
    (h : IsLocalMax (fun x => W.num x / W.den x) t) : W.L.m * t < W.L.p := by
  have hl : 0 < W.L.val t := pos_of_mul_pos_right hn (sq_nonneg _)
  have hf := (((line (W.at' ht)).mul (line (W.bt ht))).mul (line (W.mt ht))).sq.mul
    (W.quadratic hl)
  obtain ⟨k, b, hk, hb, hc⟩ := cubicLog W.dd W.nn (W.tp ht) (W.pos _ (W.tp ht))
  have hg := ((Log.id (W.tp ht)).mul
    (((line (W.ct ht)).mul (line (W.dt ht))).mul (line (W.jt ht)))).mul (hc.times W.o)
  have he : ∀ᶠ x in 𝓝 t, 0 < W.den x := by
    filter_upwards [lt_mem_nhds ht] with x hx using W.positive hx.le
  obtain ⟨h₁, h₂⟩ := Late566.compare hf hg hn he h
  have h₃ : W.c / (t - W.c) < 1 + 2 * (W.b / (t - W.b)) := by
    have hp := sub_pos.mpr (W.ct ht)
    have hq := sub_pos.mpr (W.bt ht)
    field_simp
    linarith only [mul_pos (W.tp ht) (show 0 < t + W.b - 2 * W.c by
      linarith only [W.dist, ht])]
  have hb' := W.ap.trans W.ab
  have hs : W.d / (t - W.d) < W.m / (t - W.m) := by
    rw [div_lt_div_iff₀ (sub_pos.mpr (W.dt ht)) (sub_pos.mpr (W.mt ht))]
    linarith only [mul_pos (W.tp ht) (sub_pos.mpr W.dm)]
  have h₄ := bend (div_pos W.ap (sub_pos.mpr (W.at' ht)))
    (div_pos hb' (sub_pos.mpr (W.bt ht))) (div_pos W.mp (sub_pos.mpr (W.mt ht)))
    hs h₃ hk hb (W.slope ht hm hl) h₁ h₂
  rw [B, div_lt_iff₀ hl] at h₄
  unfold Twin.Pair.val Twin.quad at h₄
  linarith only [h₄]

omit ht in
/-- No strict interior improvement over the contact value is required. -/
theorem radius (hn : ∀ x ∈ Icc W.p W.q, W.den x ≤ W.num x)
    (hp : W.num W.p = W.den W.p) (hq : W.num W.q = W.den W.q) :
    W.L.m * W.p < W.L.p := by
  rcases le_total W.L.m 0 with hm | hm
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hm W.pp.le) W.L.pp
  have hf : Continuous W.num := by unfold num Twin.Pair.val Twin.quad; fun_prop
  have hg : Continuous W.den := by unfold den; fun_prop
  obtain ⟨t, ht, he⟩ := peak W.pq hf hg (fun _ hx => W.positive hx.1) hn hp hq
  have hh := (W.positive ht.1.le).trans_le (hn _ (Ioo_subset_Icc_self ht))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.1.le hm) (W.drop ht.1 hm hh he)

end Window

end
end SPR.N8.Late566
