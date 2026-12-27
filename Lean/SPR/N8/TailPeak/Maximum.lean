import SPR.N8.TailPeak.Relative

/-!
# A maximum between two contacts

An interior maximum of value zero is sufficient. No assumption on
other zeros, or on the multiplicities at the endpoints, is needed.
-/

namespace SPR.N8.TailPeak

open Polynomial

noncomputable section

open Set Filter Topology

theorem interior {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (ha : f a = 0) (hb : f b = 0)
    (hn : ∀ t ∈ Icc a b, 0 ≤ f t) : ∃ t ∈ Ioo a b, IsLocalMax f t := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc
  have hl {t : ℝ} (ht : t ∈ Ioo a b) (he : f x ≤ f t) : IsLocalMax f t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz
    exact (hm (Ioo_subset_Icc_self hz)).trans he
  by_cases h : x ∈ Ioo a b
  · exact ⟨x,h,hl h le_rfl⟩
  obtain ⟨t,at',tb⟩ := exists_between hab
  have ht : t ∈ Ioo a b := ⟨at',tb⟩
  refine ⟨t,ht,hl ht (le_trans ?_ (hn t (Ioo_subset_Icc_self ht)))⟩
  have he : x = a ∨ x = b := by
    simp only [mem_Ioo] at h
    rcases hx with ⟨h₁,h₂⟩
    grind
  rcases he with rfl|rfl <;> simp_all

end
end SPR.N8.TailPeak
