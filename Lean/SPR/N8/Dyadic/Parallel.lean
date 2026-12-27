import SPR.N8.Dyadic.Scalar

/-!
# Bounding a weighted harmonic sum in both directions
-/

namespace SPR.N8.Dyadic

noncomputable section

private theorem mono {x y z X Y Z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ Z)
    (ha : x ≤ X) (hb : y ≤ Y) (hc : Z ≤ z) :
    x * y * (X * (1 + Z) + Y) ≤ X * Y * (x * (1 + z) + y) := by
  have hX := hx.trans ha
  have hY := hy.trans hb
  linarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hy hY),
    mul_le_mul_of_nonneg_left
      (mul_le_mul hb (add_le_add_right hc 1) (by positivity) hY)
      (mul_nonneg hx hX)]

variable {a b c : ℕ} {x y z : ℝ}

theorem Lo.partial (h : Lo a x) (k : Lo b y) (l : Hi c z) (hp : 0 < x) :
    Lo (partialLo a b c) (x * y / (x * (1 + z) + y)) := by
  have hy := k.nn
  have hz := l.nn
  by_cases ha : a = 0
  · simp only [partialLo, ha, down, quot, zero_mul, Nat.zero_div]
    exact Lo.zero (by positivity)
  have hv := vzero.symm.trans_lt (vlt.mpr (Nat.pos_of_ne_zero ha))
  have hw := Dyadic.nn b
  have hu := Dyadic.nn c
  have h₀ := Hi.self a
  have h₁ := Hi.self b
  have h₂ := (Lo.self a).mul (Lo.self b)
  have h₃ := (h₀.mul (Hi.one.add (Hi.self c))).add h₁
  apply (h₂.div h₃ (by positivity)).to
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mono (Dyadic.nn a) hw hz h.le k.le l.le

theorem Hi.partial (h : Hi a x) (k : Hi b y) (l : Lo c z) (hp : 0 < x)
    (hu : x * y / (x * (1 + z) + y) ≤ 1) :
    Hi (partialHi a b c) (x * y / (x * (1 + z) + y)) := by
  have hx := hp.trans_le h.le
  have hy := k.nn
  have hz := l.nn
  have hw := Dyadic.nn b
  have hv := Dyadic.nn c
  have h₀ := Hi.self a
  have h₁ := Hi.self b
  have h₂ := ((Lo.self a).add ((Lo.self a).mul (Lo.self c))).add (Lo.self b)
  rw [show val a + val a * val c = val a * (1 + val c) by ring] at h₂
  apply (h₀.mul h₁).ratio h₂ (by positivity) hu
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mono hp.le hy hv h.le k.le l.le

end
end SPR.N8.Dyadic
