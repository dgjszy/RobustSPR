import SPR.N9.Bend.ThirdCost

/-!
# Conditional replacement of two roots in both of the actual readings
-/

namespace SPR.N9.Bend

noncomputable section


open Normal SplitGain Ratio Polynomial

namespace Fan

variable (L : Fan)


/-- The hypothesis negates the desired lower bound in (1638). -/
def short : Prop :=
  (L.S₀ - L.D₀) * (L.P₀ - L.D₀) ≤ (1 - L.D₀) * (L.X₀ - L.D₀)

theorem swap (hs : L.short) {t : ℝ} (ht : L.X₀ < t) :
    (t - 1) * (t - L.X₀) < (t - L.S₀) * (t - L.P₀) := by
  have h := mul_pos (sub_pos.mpr L.SX) (sub_pos.mpr L.PX)
  have h₀ : 0 < L.X₀ + 1 - L.S₀ - L.P₀ := by
    apply pos_of_mul_pos_right _ (sub_pos.mpr (L.cut.D1.trans L.cut.X1)).le
    unfold short at hs
    change 0 < (L.X₀ - L.D₀) * (L.X₀ + 1 - L.S₀ - L.P₀)
    linarith only [hs,h]
  linarith only [h,mul_pos (sub_pos.mpr ht) h₀]

def charge := L.X₀ + 1 - L.X₀ / L.E₀

theorem charge_lt : L.charge * L.H₁.eval L.a < L.E₀ * L.H.eval L.a := by
  change (L.Y L.ξ + 1 - L.Y L.ξ / L.Y L.η) * L.H₁.eval L.a < L.Y L.η * L.H.eval L.a
  have hx := sub_pos.mpr L.aξ
  have ha := sub_pos.mpr L.aA
  have he := sub_pos.mpr L.aη
  unfold Y
  field_simp
  linarith only [L.low_cost]

theorem price_pos : 0 < L.priceU :=
  mul_pos (mul_pos L.yu (pow_pos (sub_pos.mpr L.hpU) 2)) (sub_pos.mpr L.UE)

theorem first_floor (hs : L.short) : L.priceU * L.charge < L.offerU * L.E₀ := by
  have hm := mul_pos (sub_pos.mpr L.U1) (sub_pos.mpr L.XU)
  have he := L.yu.trans L.UE
  have h₁ := mul_lt_mul_of_pos_right (L.swap hs L.XU) (mul_pos L.price_pos L.H₀p)
  have h₂ : L.priceU * L.H.eval L.a < L.offerU * L.H₁.eval L.a := by
    apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [h₁,L.reading]
  apply lt_of_mul_lt_mul_right _ L.H₁p.le
  linarith only [mul_lt_mul_of_pos_right h₂ he,mul_lt_mul_of_pos_left L.charge_lt L.price_pos]

theorem Xb : L.X₀ < L.b₀ := L.descending L.ab L.bξ
theorem hb : L.H₀ < L.b₀ := L.descending L.ab L.bh

theorem second_floor (hs : L.short) :
    (L.b₀ - 1) * (L.b₀ - L.X₀) * L.b₀ * (L.b₀ - L.H₀) ^ 2 <
      (L.b₀ - L.C₀) * (L.b₀ - L.D₀) * (L.b₀ - L.Z₀) ^ 2 * (L.b₀ - L.B₀) := by
  have h := L.cheap_cost
  rw [L.upper_gap L.bs,L.upper_gap L.bh,L.upper_gap L.bπ,L.upper_gap L.bc,
    L.upper_gap L.bd,L.upper_gap L.bZ,L.upper_gap L.bB] at h
  have ht := mul_lt_mul_of_pos_right (L.swap hs L.Xb)
    (mul_pos L.yb (pow_pos (sub_pos.mpr L.hb) 2))
  linarith only [h,ht]

end Fan

end
end SPR.N9.Bend

