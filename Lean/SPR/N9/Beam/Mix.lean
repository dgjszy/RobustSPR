import SPR.N9.Beam.Jet

/-!
# The same two positive weights read the value and the derivative
-/

namespace SPR.N9.Beam

noncomputable section


/-- Equality of two moments, with the same physical weights. -/
structure Mix (x y A B C a b c : ℝ) : Prop where
  xp : 0 < x
  yp : 0 < y
  value : (x + y) * A = x * B + y * C
  slope : (x + y) * a = x * b + y * c

namespace Mix

variable {x y A B C a b c p q d z : ℝ}

theorem lower (h : Mix x y A B C a b c) (hb : d < b) (hc : d < c) :
    d < a := by
  apply lt_of_mul_lt_mul_left _ (add_pos h.xp h.yp).le
  rw [h.slope,add_mul]
  exact add_lt_add (mul_lt_mul_of_pos_left hb h.xp) (mul_lt_mul_of_pos_left hc h.yp)

theorem tangent (h : Mix x y A B C a b c) (ha : p * (1 + (a - q) * z) < A)
    (hb : B ≤ p * (1 + (b - q) * z)) (hc : C ≤ p * (1 + (c - q) * z)) : False := by
  have hv := h.value
  have hs := congrArg (fun t => p * t * z) h.slope
  linarith only [hv,hs,mul_lt_mul_of_pos_left ha (add_pos h.xp h.yp),
    mul_le_mul_of_nonneg_left hb h.xp.le,mul_le_mul_of_nonneg_left hc h.yp.le]

end Mix

theorem mix {L : Axis} {f g h : ℝ → ℝ} {A B C a b c : ℝ}
    (hf : Jet L 9 f A a) (hg : Jet L 9 g B b) (hh : Jet L 9 h C c)
    (he : f L.a = g L.a + h L.a) (he' : f L.b = g L.b + h L.b)
    (hm : IsLocalMin (fun t => f t - (g t + h t)) L.a)
    (hp : 0 < g L.a) (hq : 0 < h L.a) : Mix (g L.a) (h L.a) A B C a b c := by
  refine ⟨hp,hq,?_,?_⟩
  · rw [← he,← hf.at_b,← hg.at_b,← hh.at_b,he',mul_add]
  have hs := hm.hasDerivAt_eq_zero (hf.rate.sub (hg.rate.add hh.rate))
  rw [he] at hs
  have ht := congrArg (fun t => t * L.w) hs
  simp only [sub_mul,add_mul,mul_assoc,div_mul_cancel₀ _ L.wn,zero_mul] at ht
  linarith only [ht]

end
end SPR.N9.Beam

