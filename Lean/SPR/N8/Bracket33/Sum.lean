import SPR.N8.Bracket33.Combine

/-!
# The portion of the sixth price paid by the fifth observation
-/

namespace SPR.N8.Tail33

noncomputable section

namespace Frame

variable (R : Frame)

/-- Lower slope derived from the first two of the last five contacts. -/
def tA := R.C / (R.z * R.δ) * R.floor

end Frame

namespace Valid

variable {R : Frame} (H : Valid R)

include H

theorem tA_pos : 0 < R.tA := mul_pos (div_pos H.Cp (mul_pos H.zp H.δp)) H.floor_pos

theorem sum_price : R.m * R.tA <
    R.Y - 1 + (1 - R.A) * R.b 1 * ((R.O - 1) / R.z) := by
  have hb := H.bpos one_pos
  have ha := sub_pos.mpr H.A1
  have hz := H.zp
  have hd := H.δp
  have hv := div_pos H.Cp (mul_pos hz hd)
  have h₁ : R.C / (R.z * R.δ) * (R.z * (R.k - 1)) < R.Y - 1 := by
    apply lt_trans _ (sub_lt_sub_right H.kY 1)
    have hk := sub_pos.mpr H.k1
    field_simp
    exact sub_lt_self R.δ one_pos
  have h₂ : R.C / (R.z * R.δ) * ((1 - R.A) * (R.N * R.b 1)) <
    (1 - R.A) * R.b 1 * ((R.O - 1) / R.z) := by
    field_simp
    have h : R.C < R.O - 1 := sub_lt_sub_right H.dO _
    linarith only [mul_lt_mul_of_pos H.Nd h H.Np (H.Cp.trans h)]
  unfold Frame.tA
  linarith only [mul_lt_mul_of_pos_left H.unit_pay hv, h₁, h₂]

end Valid

namespace Test

variable {R : Frame} (T : Test R) (H : Valid R)

include H

theorem price {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (hab : 1 ≤ a + a * R.tA)
    (hv : a * (R.Y - R.v) ≤ T.V) (hx : a * ((1 - R.A) * R.b 1 * ((R.O - 1) / R.z)) ≤ T.X)
    (he : 1 < T.e) (hn : T.e ≤ R.n)
    (hy : u * R.priceY ≤ (R.y - T.e + T.J R.y) / (R.p - R.y)) :
    R.Demand a (a * R.tA) u := by
  have h₁ := mul_le_mul_of_nonneg_left (sub_lt_sub_right H.Y1 R.v).le ha.le
  have h₂ := mul_lt_mul_of_pos_left H.sum_price ha
  have h₃ := mul_pos ha (mul_pos (mul_pos (sub_pos.mpr H.A1) (H.bpos one_pos))
    (div_pos (sub_pos.mpr H.O1) H.zp))
  apply T.combine H hab (h₁.trans hv) _ hn (add_pos (sub_pos.mpr he) (h₃.trans_le hx)) hu hy
  unfold Frame.m at *
  linarith only [hv, hx, h₂]

theorem original {a : ℝ} (ha : 0 < a) (hab : 1 ≤ a + a * R.tA)
    (hv : a * (R.Y - R.v) ≤ T.V) (hx : a * ((1 - R.A) * R.b 1 * ((R.O - 1) / R.z)) ≤ T.X)
    (he : T.e = R.γ) (hy : R.priceY * (R.p - R.y) ≤ T.J R.y) :
    R.Demand a (a * R.tA) 1 := by
  apply T.price H ha one_pos hab hv hx (he.symm ▸ H.γ1) (he.symm ▸ H.gn.le)
  rw [one_mul, le_div_iff₀ (sub_pos.mpr H.yp'), he]
  exact hy.trans (le_add_of_nonneg_left (sub_pos.mpr H.γy).le)

end Test

end
end SPR.N8.Tail33
