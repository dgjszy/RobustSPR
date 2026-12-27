import SPR.N9.OuterPair.Rate

/-!
# A product inequality at the two outer poles of the same lower spectrum
-/

namespace SPR.N9.Pole44.Chart
noncomputable section

open SPR.N8 Set
variable (C : Chart)

theorem reduced_order :
    StrictAntiOn (fun u => C.evenQuote u * C.outerPrice u) (Ioo C.h C.δ) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo ..)
  · intro t ht
    obtain ⟨v, _, hv⟩ := C.reduced_negative ht
    exact hv.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨v, hv, hd⟩ := C.reduced_negative (interior_subset ht : t ∈ Ioo C.h C.δ)
    rwa [hd.deriv]

theorem strict_price {a b : ℝ} (ha : C.outside a) (hb : C.outside b)
    (hab : a < b) (hr : C.evenQuote a < C.evenQuote b) : C.outerPrice b < C.outerPrice a := by
  have hd := C.reduced_order ha hb hab
  exact lt_of_mul_lt_mul_left ((mul_lt_mul_of_pos_right hr (C.price_pos hb.1)).trans hd)
    (div_pos (C.even_pos ha) (C.blade_pos ha.1)).le

theorem outer_cost {a b : ℝ} (ha : C.outside a) (hb : C.outside b)
    (hab : a < b) (hr : C.evenQuote a < C.evenQuote b) :
    (a - C.h) * (2 * (b - C.h) + (C.h - C.y)) < (C.h - C.τ) * (C.h - C.y) := by
  apply OuterPair.secant (sub_pos.mpr ha.1) (sub_lt_sub_right hab _)
    (sub_pos.mpr C.τh) (sub_pos.mpr C.yh)
  simp only [OuterPair.price, sub_add_sub_cancel]
  exact C.strict_price ha hb hab hr

theorem joint_cost {L : Twin.Pair} (h : C.Fact L) :
    (min C.j C.ν - C.h) * (2 * (max C.j C.ν - C.h) + (C.h - C.y)) < (C.h - C.τ) * (C.h - C.y) := by
  have hj := C.even_quote h C.hj (.inl rfl)
  have hn := C.even_quote h C.hν (.inr rfl)
  rcases lt_trichotomy C.j C.ν with he|he|he
  · rw [min_eq_left he.le, max_eq_right he.le]
    exact C.outer_cost C.jo C.νo he (by
      rw [hj, hn]
      exact C.rise_from_y h (C.yh.trans C.hj) he.le he)
  · rw [← he, min_self, max_self]
    have hp := pos_of_mul_pos_right (C.coincident h he)
      (show 0 ≤ C.evenQuote C.j from (div_pos (C.even_pos C.jo) (C.blade_pos C.hj)).le)
    have hd := C.price_drop C.jo
    apply OuterPair.diagonal (sub_pos.mpr C.hj) (sub_pos.mpr C.τh) (sub_pos.mpr C.yh)
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
    unfold priceRate at hd
    linarith only [hd, hp]
  · rw [min_eq_right he.le, max_eq_left he.le]
    exact C.outer_cost C.νo C.jo he (by
      rw [hj, hn]
      exact C.rise_from_y h (C.yh.trans C.hν) le_rfl he)

end
end SPR.N9.Pole44.Chart
